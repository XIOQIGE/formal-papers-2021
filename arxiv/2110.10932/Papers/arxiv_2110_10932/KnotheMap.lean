module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Kernel.Sub

/-!
# Inductive Knothe-Rosenblatt Rearrangement on Euclidean Space

This module formalizes the inductive Knothe-Rosenblatt rearrangement `T_K : ℝ^d → ℝ^d` and its
associated transport coupling `γ_K = (Id × T_K)_# μ` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2110_10932.initProj`: continuous linear projection onto the first `d` coordinates.
* `Papers.arxiv_2110_10932.lastProj`: continuous linear projection onto the last coordinate.
* `Papers.arxiv_2110_10932.splitLastEquiv`: linear homeomorphism `ℝ^(d + 1) ≃L[ℝ] ℝ^d × ℝ`.
* `Papers.arxiv_2110_10932.prefixProj`: continuous linear projection onto the first `k ≤ d`
  coordinates.
* `Papers.arxiv_2110_10932.volume_preserving_splitLastEquiv`: `splitLastEquiv` preserves
  Lebesgue measure.
* `Papers.arxiv_2110_10932.ae_nullSingletonClass_condDistrib_lastProj`: conditional
  distributions along the last coordinate are a.e. atomless when `μ ≪ volume`.
* `Papers.arxiv_2110_10932.knotheMap`: inductive Knothe-Rosenblatt rearrangement `T_K`.
* `Papers.arxiv_2110_10932.knotheCoupling`: graph coupling `(Id × T_K)_# μ`.
* `Papers.arxiv_2110_10932.knotheMap_triangular`: triangularity of `knotheMap`.
* `Papers.arxiv_2110_10932.knotheMap_monotone_last`: monotonicity in the last coordinate on the
  open quantile-domain locus.
* `Papers.arxiv_2110_10932.isCoupling_knotheCoupling`: `knotheCoupling d μ ν` is a coupling of
  `μ` and `ν` whenever `μ ≪ volume`.
* `Papers.arxiv_2110_10932.knotheMap_symm_comp_ae_eq_id`: `knotheMap d ν μ ∘ knotheMap d μ ν`
  equals `id` `μ`-a.e. when both `μ ≪ volume` and `ν ≪ volume`.

## Source correspondence

* `neurips_2021.tex` (Section 2.1, paragraph `\label{knothe}`, lines 199-202).
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

/-! ### Coordinate projections and volume preservation -/

/-- Projection from `EuclideanSpace ℝ (Fin (d + 1))` onto its first `d` coordinates. -/
def initProj {d : ℕ} :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i : Fin d ↦ x i.castSucc
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)

@[simp]
lemma initProj_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    initProj x i = x i.castSucc := by rfl

/-- Projection from `EuclideanSpace ℝ (Fin (d + 1))` onto its last coordinate. -/
def lastProj {d : ℕ} : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last d)

@[simp]
lemma lastProj_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    lastProj x = x (Fin.last d) := by rfl

/-- Linear homeomorphism splitting `EuclideanSpace ℝ (Fin (d + 1))` into its first `d`
coordinates and its last coordinate. -/
def splitLastEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ where
  toFun x := (initProj x, lastProj x)
  invFun p := WithLp.toLp 2 (Fin.snoc p.1 p.2)
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [lastProj_apply]
    · intro j; simp [initProj_apply]
  right_inv p := Prod.ext (by ext i; simp [initProj_apply]) (by simp [lastProj_apply])
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  continuous_toFun := initProj.continuous.prodMk lastProj.continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]; exact continuous_snd
    · intro j
      simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst

@[simp]
lemma splitLastEquiv_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    splitLastEquiv d x = (initProj x, lastProj x) := by rfl

@[simp]
lemma splitLastEquiv_symm_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    (splitLastEquiv d).symm p = WithLp.toLp 2 (Fin.snoc p.1 p.2) := by rfl

lemma initProj_splitLastEquiv_symm {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    initProj ((splitLastEquiv d).symm p) = p.1 := by ext i; simp

lemma lastProj_splitLastEquiv_symm {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    lastProj ((splitLastEquiv d).symm p) = p.2 := by simp

/-- Continuous linear projection from `EuclideanSpace ℝ (Fin d)` onto its first `k`
coordinates (`k ≤ d`). -/
def prefixProj {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 fun i : Fin k ↦ x (Fin.castLE hk i)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castLE hk i))

@[simp]
lemma prefixProj_apply {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin k) : prefixProj k hk x i = x (Fin.castLE hk i) := by rfl

lemma prefixProj_comp_initProj {d k : ℕ} (hk : k ≤ d) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    prefixProj k hk (initProj x) = prefixProj k (Nat.le_succ_of_le hk) x := by
  ext i; rfl

/-- The coordinate-splitting equivalence `splitLastEquiv d` preserves Lebesgue measure. -/
theorem volume_preserving_splitLastEquiv (d : ℕ) :
    MeasurePreserving (splitLastEquiv d) volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  have h3 : MeasurePreserving (Prod.swap : ℝ × (Fin d → ℝ) → (Fin d → ℝ) × ℝ)
      volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin d → ℝ))))
  have h4 : MeasurePreserving
      (Prod.map (@WithLp.toLp 2 (Fin d → ℝ)) (id : ℝ → ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (PiLp.volume_preserving_toLp (Fin d)).prod (MeasurePreserving.id volume)
  refine (((h4.comp h3).comp h2).comp h1).congr (splitLastEquiv d).continuous.measurable
    (ae_of_all _ fun x ↦ ?_)
  refine Prod.ext (by ext i; simp [Fin.init_def]) ?_
  simp [lastProj_apply]

/-- Pushing forward a Lebesgue-absolutely-continuous measure along `initProj` preserves absolute
continuity with respect to Lebesgue measure. -/
theorem map_initProj_absolutelyContinuous {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))} (hμ : μ ≪ volume) :
    μ.map initProj ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply initProj.continuous.measurable hs]
  refine hμ ?_
  have hpre : initProj ⁻¹' s = splitLastEquiv d ⁻¹' (s ×ˢ univ) := by ext x; simp
  rw [hpre, (volume_preserving_splitLastEquiv d).measure_preimage
    (hs.prod MeasurableSet.univ).nullMeasurableSet]
  change (volume.prod volume) (s ×ˢ univ) = 0
  rw [Measure.prod_prod, hvol, zero_mul]

/-- Pushing forward a Lebesgue-absolutely-continuous measure along `prefixProj k hk` preserves
absolute continuity with respect to Lebesgue measure. -/
theorem map_prefixProj_absolutelyContinuous :
    ∀ {d k : ℕ} (hk : k ≤ d) {μ : Measure (EuclideanSpace ℝ (Fin d))},
      μ ≪ volume → μ.map (prefixProj k hk) ≪ volume
  | _, 0, _, _, _ => by
      refine Measure.AbsolutelyContinuous.mk fun s _ hvol ↦ ?_
      have h0 : s = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have huniv : s = univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
          simpa [Subsingleton.elim y x] using hx
        rw [huniv, volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (mem_univ 0)] at hvol
        exact one_ne_zero hvol
      simp [h0]
  | 0, k + 1, hk, _, _ => absurd hk (Nat.not_succ_le_zero k)
  | n + 1, k + 1, hk, μ, hμ => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hkn : k = n := Nat.succ.inj heq
        subst hkn
        have hid : (prefixProj (k + 1) hk :
            EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))) = id := by
          ext x i; rfl
        simpa [hid] using hμ
      · have hle : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        have heq : (prefixProj (k + 1) hk :
            EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (k + 1))) =
            prefixProj (k + 1) hle ∘ initProj := by ext x i; rfl
        rw [heq, ← Measure.map_map (prefixProj (k + 1) hle).continuous.measurable
          initProj.continuous.measurable]
        exact map_prefixProj_absolutelyContinuous hle (map_initProj_absolutelyContinuous hμ)

/-! ### Conditional atomlessness under absolute continuity -/

/-- If `μ ≪ volume` on `EuclideanSpace ℝ (Fin (d + 1))`, then for `(μ.map initProj)`-almost
every `x'`, the conditional distribution of `lastProj` given `initProj = x'` is atomless. -/
theorem ae_nullSingletonClass_condDistrib_lastProj {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    ∀ᵐ x' ∂(μ.map initProj), NullSingletonClass (condDistrib lastProj initProj μ x') := by
  let κ := condDistrib lastProj initProj μ
  let η : Kernel (EuclideanSpace ℝ (Fin d) × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ κ p.1 {p.2} :=
    Kernel.measurable_apply_singleton η measurable_snd
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | 0 < κ p.1 {p.2}}
  have hS : MeasurableSet S := hm measurableSet_Ioi
  have hvolS : (volume.prod volume) S = 0 := by
    refine Measure.measure_prod_null_of_ae_null hS (ae_of_all _ fun x' ↦ ?_)
    have hcnt : {y : ℝ | 0 < κ x' {y}}.Countable := by
      convert Measure.countable_meas_level_set_pos (μ := κ x') measurable_id using 2
      ext z; simp [eq_comm]
    exact hcnt.measure_zero volume
  have hacSplit : μ.map (splitLastEquiv d) ≪ volume.prod volume := by
    refine Measure.AbsolutelyContinuous.mk fun t ht hvolt ↦ ?_
    rw [Measure.map_apply (splitLastEquiv d).continuous.measurable ht]
    refine hμ ?_
    rw [(volume_preserving_splitLastEquiv d).measure_preimage ht.nullMeasurableSet]
    exact hvolt
  have hcomp : (μ.map initProj) ⊗ₘ κ = μ.map (splitLastEquiv d) := by
    have hmap : (fun a ↦ (initProj a, lastProj a)) = splitLastEquiv d := rfl
    rw [← hmap]
    exact compProd_map_condDistrib (μ := μ) initProj.continuous.measurable.aemeasurable
      lastProj.continuous.measurable.aemeasurable
  have hS0 : ((μ.map initProj) ⊗ₘ κ) S = 0 := by rw [hcomp]; exact hacSplit hvolS
  rw [Measure.compProd_apply hS,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)] at hS0
  filter_upwards [hS0] with x' hx'
  refine ⟨fun y ↦ ?_⟩
  by_contra hy
  have hpos : 0 < κ x' {y} := pos_iff_ne_zero.mpr hy
  have hsub : ({y} : Set ℝ) ⊆ Prod.mk x' ⁻¹' S := fun z hz ↦ by
    rw [mem_singleton_iff.mp hz]; exact hpos
  exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hx'.le) bot_le)

/-! ### Joint measurability of conditional CDFs and quantiles -/

private lemma measurable_cdf_eval {α : Type*} [MeasurableSpace α] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hprob : ∀ a, IsProbabilityMeasure (ρ a)) (q : ℝ) :
    Measurable fun a ↦ cdf (ρ a) q := by
  have heq : (fun a ↦ cdf (ρ a) q) = fun a ↦ ((ρ a) (Iic q)).toReal := by
    ext a; have := hprob a; rw [cdf_eq_real, Measure.real]
  rw [heq]
  exact ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Iic).comp hρ)

private lemma measurable_cdf_family {α : Type*} [MeasurableSpace α] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hprob : ∀ a, IsProbabilityMeasure (ρ a)) :
    Measurable fun p : α × ℝ ↦ cdf (ρ p.1) p.2 := by
  let dyadic : ℕ → ℝ → ℝ := fun n y ↦ (((⌊y * (2 : ℝ) ^ n⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
  have hlt_dyadic : ∀ n y, y < dyadic n y := fun n y ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [dyadic]; rw [lt_div_iff₀ h2]; push_cast; exact Int.lt_floor_add_one _
  have hdyadic_le : ∀ n y, dyadic n y ≤ y + (2⁻¹ : ℝ) ^ n := fun n y ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [dyadic]; rw [div_le_iff₀ h2, add_mul, inv_pow, inv_mul_cancel₀ h2.ne']
    have hfl : ((⌊y * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) ≤ y * (2 : ℝ) ^ n := Int.floor_le _
    push_cast; linarith
  have hmeas_approx : ∀ n : ℕ, Measurable fun p : α × ℝ ↦ cdf (ρ p.1) (dyadic n p.2) := by
    intro n
    refine measurable_of_Iio fun c ↦ ?_
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpre : (fun p : α × ℝ ↦ cdf (ρ p.1) (dyadic n p.2)) ⁻¹' Iio c =
        ⋃ k : ℤ, (Prod.snd ⁻¹' Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)) ∩
          (Prod.fst ⁻¹' ((fun a ↦ cdf (ρ a) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)) ⁻¹' Iio c)) := by
      ext p
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_Ico]
      refine ⟨fun hp ↦ ⟨⌊p.2 * (2 : ℝ) ^ n⌋, ⟨?_, ?_⟩, hp⟩, fun ⟨k, ⟨hk1, hk2⟩, hpk⟩ ↦ ?_⟩
      · rw [div_le_iff₀ h2]; exact Int.floor_le _
      · rw [lt_div_iff₀ h2]; push_cast; exact Int.lt_floor_add_one _
      · have hfl : ⌊p.2 * (2 : ℝ) ^ n⌋ = k := by
          rw [Int.floor_eq_iff]
          refine ⟨(div_le_iff₀ h2).mp hk1, ?_⟩
          rw [lt_div_iff₀ h2] at hk2; push_cast at hk2; exact hk2
        simpa [dyadic, hfl] using hpk
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (measurable_snd measurableSet_Ico).inter
      (measurable_fst ((measurable_cdf_eval ρ hρ hprob _) measurableSet_Iio))
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hpow : Tendsto (fun n : ℕ ↦ p.2 + (2⁻¹ : ℝ) ^ n) atTop (𝓝 p.2) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
  have hlim : Tendsto (fun n ↦ dyadic n p.2) atTop (𝓝 p.2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ (hlt_dyadic n p.2).le) (fun n ↦ hdyadic_le n p.2)
  exact ((cdf (ρ p.1)).right_continuous p.2).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n ↦ (hlt_dyadic n p.2).le))

private lemma measurable_quantile_one {α : Type*} [MeasurableSpace α] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hprob : ∀ a, IsProbabilityMeasure (ρ a)) :
    Measurable fun a ↦ (ρ a).quantile 1 := by
  refine measurable_of_Iio fun c ↦ ?_
  have hpre : (fun a ↦ (ρ a).quantile 1) ⁻¹' Iio c =
      (if 0 < c then ⋂ q : ℚ, {a | cdf (ρ a) q < 1} else ∅) ∪
        ⋃ q : ℚ, if (q : ℝ) < c then {a | 1 ≤ cdf (ρ a) q} else ∅ := by
    ext a
    have := hprob a
    have hbdd := Measure.bddBelow_setOf_le_cdf (ρ a) zero_lt_one
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion]
    constructor
    · intro ha
      rw [Measure.quantile_def] at ha
      rcases Set.eq_empty_or_nonempty {x : ℝ | 1 ≤ cdf (ρ a) x} with hE | hNE
      · left
        have h0c : 0 < c := by simpa [hE] using ha
        simp only [h0c, ↓reduceIte, mem_iInter, mem_ofPred_eq]
        intro q
        by_contra hq
        have hmem : (q : ℝ) ∈ ({x : ℝ | 1 ≤ cdf (ρ a) x} : Set ℝ) := not_lt.mp hq
        rw [hE] at hmem
        exact hmem
      · right
        obtain ⟨x, hx1, hxc⟩ := (csInf_lt_iff hbdd hNE).mp ha
        obtain ⟨q, hxq, hqc⟩ := exists_rat_btwn hxc
        refine ⟨q, ?_⟩
        simp only [hqc, ↓reduceIte, mem_ofPred_eq]
        exact hx1.trans (monotone_cdf (ρ a) hxq.le)
    · rintro (h | ⟨q, hq⟩)
      · by_cases h0c : 0 < c
        · simp only [h0c, ↓reduceIte, mem_iInter, mem_ofPred_eq] at h
          have hE : {x : ℝ | 1 ≤ cdf (ρ a) x} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            obtain ⟨q, hxq⟩ := exists_rat_gt x
            exact (monotone_cdf (ρ a) hxq.le).trans_lt (h q)
          rw [Measure.quantile_def, hE, Real.sInf_empty]
          exact h0c
        · simp [h0c] at h
      · by_cases hqc : (q : ℝ) < c
        · simp only [hqc, ↓reduceIte, mem_ofPred_eq] at hq
          rw [Measure.quantile_def]
          exact (csInf_le hbdd hq).trans_lt hqc
        · simp [hqc] at hq
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q ↦ ?_)
  · split_ifs
    · exact MeasurableSet.iInter fun q ↦ (measurable_cdf_eval ρ hρ hprob q) measurableSet_Iio
    · exact MeasurableSet.empty
  · split_ifs
    · exact (measurable_cdf_eval ρ hρ hprob q) measurableSet_Ici
    · exact MeasurableSet.empty

private lemma measurable_quantile_family {α : Type*} [MeasurableSpace α] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hprob : ∀ a, IsProbabilityMeasure (ρ a)) :
    Measurable fun p : α × ℝ ↦ (ρ p.1).quantile p.2 := by
  let g : α × ℝ → α × Ioo (0 : ℝ) 1 := fun p ↦
    (p.1, ⟨if p.2 ∈ Ioo (0 : ℝ) 1 then p.2 else 1 / 2, by
      split_ifs with h <;> [exact h; norm_num]⟩)
  have hmid : Measurable fun p : α × ℝ ↦ if p.2 ∈ Ioo (0 : ℝ) 1 then p.2 else 1 / 2 :=
    Measurable.ite (measurable_snd measurableSet_Ioo) measurable_snd measurable_const
  have hg : Measurable g := measurable_fst.prodMk hmid.subtype_mk
  have hIoo : Measurable fun p : α × ℝ ↦ (ρ p.1).quantile (g p).2 :=
    (Measure.measurable_quantile_cdf_family ρ hρ hprob).comp hg
  have h1 : Measurable fun p : α × ℝ ↦ (ρ p.1).quantile 1 :=
    (measurable_quantile_one ρ hρ hprob).comp measurable_fst
  have heq : (fun p : α × ℝ ↦ (ρ p.1).quantile p.2) = fun p ↦
      if p.2 ∈ Ioo (0 : ℝ) 1 then (ρ p.1).quantile (g p).2
      else if p.2 = 1 then (ρ p.1).quantile 1 else 0 := by
    ext p
    split_ifs with hIoo_mem h1_eq
    · simp [g, hIoo_mem]
    · rw [h1_eq]
    · simp only [mem_Ioo, not_and, not_lt] at hIoo_mem
      rcases le_or_gt p.2 0 with hle | hgt
      · exact Measure.quantile_of_nonpos (ρ p.1) hle
      · exact Measure.quantile_of_one_lt (ρ p.1) (lt_of_le_of_ne (hIoo_mem hgt) (Ne.symm h1_eq))
  rw [heq]
  exact Measurable.ite (measurable_snd measurableSet_Ioo) hIoo
    (Measurable.ite (measurable_snd (measurableSet_singleton 1)) h1 measurable_const)

/-! ### Inductive Knothe-Rosenblatt rearrangement and coupling -/

private def knotheMapStep {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (prev : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (splitLastEquiv n).symm (prev (initProj x),
    (condDistrib lastProj initProj ν (prev (initProj x))).quantile
      (cdf (condDistrib lastProj initProj μ (initProj x)) (lastProj x)))

/-- The inductive Knothe-Rosenblatt rearrangement `T_K : ℝ^d → ℝ^d` from `μ` to `ν`
(`neurips_2021.tex`, Section 2.1). When either `μ` or `ν` is not finite, defaults to `0`. -/
def knotheMap : (d : ℕ) →
    Measure (EuclideanSpace ℝ (Fin d)) →
    Measure (EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, _, _, _ => 0
  | n + 1, μ, ν, x => by
      classical
      exact if h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν then
        @knotheMapStep n μ ν h.1 h.2
          (knotheMap n (μ.map initProj) (ν.map initProj)) x
      else 0

@[simp]
lemma knotheMap_zero (μ ν : Measure (EuclideanSpace ℝ (Fin 0)))
    (x : EuclideanSpace ℝ (Fin 0)) : knotheMap 0 μ ν x = 0 := by rfl

lemma knotheMap_succ_apply {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [hμ : IsFiniteMeasure μ] [hν : IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    knotheMap (n + 1) μ ν x = (splitLastEquiv n).symm
      (knotheMap n (μ.map initProj) (ν.map initProj) (initProj x),
        (condDistrib lastProj initProj ν
          (knotheMap n (μ.map initProj) (ν.map initProj) (initProj x))).quantile
          (cdf (condDistrib lastProj initProj μ (initProj x)) (lastProj x))) := by
  classical
  simp [knotheMap, knotheMapStep, hμ, hν]

private lemma knotheMap_succ_of_not_finite {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hnot : ¬ (IsFiniteMeasure μ ∧ IsFiniteMeasure ν)) :
    knotheMap (n + 1) μ ν = fun _ ↦ 0 := by
  classical
  funext x
  dsimp [knotheMap]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- The Knothe-Rosenblatt transport plan `γ_K = (Id × T_K)_# μ`. -/
def knotheCoupling (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  μ.map fun x ↦ (x, knotheMap d μ ν x)

lemma knotheCoupling_def (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    knotheCoupling d μ ν = μ.map fun x ↦ (x, knotheMap d μ ν x) := by rfl

private lemma measurable_knotheMapStep {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {prev : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hprev : Measurable prev) :
    Measurable (knotheMapStep μ ν prev) := by
  unfold knotheMapStep
  let κμ := condDistrib lastProj initProj μ
  let κν := condDistrib lastProj initProj ν
  have hp : Measurable fun x ↦ prev (initProj x) := hprev.comp initProj.continuous.measurable
  have hcdf := (measurable_cdf_family κμ κμ.measurable (fun _ ↦ inferInstance)).comp
    (initProj.continuous.measurable.prodMk lastProj.continuous.measurable)
  have hq := (measurable_quantile_family κν κν.measurable (fun _ ↦ inferInstance)).comp
    (hp.prodMk hcdf)
  exact (splitLastEquiv n).symm.continuous.measurable.comp (hp.prodMk hq)

/-- Measurability of the Knothe-Rosenblatt rearrangement `knotheMap d μ ν`. -/
theorem measurable_knotheMap :
    ∀ (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))), Measurable (knotheMap d μ ν)
  | 0, _, _ => measurable_const
  | n + 1, μ, ν => by
      classical
      by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
      · have hμFin : IsFiniteMeasure μ := hfin.1
        have hνFin : IsFiniteMeasure ν := hfin.2
        have heq : knotheMap (n + 1) μ ν =
            @knotheMapStep n μ ν hμFin hνFin
              (knotheMap n (μ.map initProj) (ν.map initProj)) := by
          funext x
          dsimp [knotheMap]
          split_ifs
          rfl
        rw [heq]
        exact @measurable_knotheMapStep n μ ν hμFin hνFin _ (measurable_knotheMap n _ _)
      · rw [knotheMap_succ_of_not_finite hfin]
        exact measurable_const

/-- `knotheMap` commutes with `initProj`. -/
lemma initProj_knotheMap {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    initProj (knotheMap (n + 1) μ ν x) =
      knotheMap n (μ.map initProj) (ν.map initProj) (initProj x) := by
  classical
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · have hμFin : IsFiniteMeasure μ := hfin.1
    have hνFin : IsFiniteMeasure ν := hfin.2
    rw [knotheMap_succ_apply, initProj_splitLastEquiv_symm]
  · have hnot : ¬ (IsFiniteMeasure (μ.map initProj) ∧ IsFiniteMeasure (ν.map initProj)) := by
      rintro ⟨h1, h2⟩
      exact hfin ⟨(Measure.isFiniteMeasure_map_iff initProj.continuous.measurable.aemeasurable).mp
        h1, (Measure.isFiniteMeasure_map_iff initProj.continuous.measurable.aemeasurable).mp h2⟩
    rw [knotheMap_succ_of_not_finite hfin]
    simp only [map_zero]
    cases n with
    | zero => simp
    | succ m => rw [knotheMap_succ_of_not_finite hnot]

/-- `knotheMap` commutes with prefix projections `prefixProj k hk`. -/
lemma prefixProj_knotheMap :
    ∀ {d k : ℕ} (hk : k ≤ d) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      (x : EuclideanSpace ℝ (Fin d)),
      prefixProj k hk (knotheMap d μ ν x) =
        knotheMap k (μ.map (prefixProj k hk)) (ν.map (prefixProj k hk)) (prefixProj k hk x)
  | _, 0, _, _, _, _ => by simp [Subsingleton.elim (prefixProj 0 _ _) 0]
  | 0, k + 1, hk, _, _, _ => absurd hk (Nat.not_succ_le_zero k)
  | n + 1, k + 1, hk, μ, ν, x => by
      rcases eq_or_lt_of_le hk with heq_kn | hlt
      · have hkn : k = n := Nat.succ.inj heq_kn
        subst hkn
        have hid : (prefixProj (k + 1) hk :
            EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))) = id := by
          ext y i; rfl
        simp [hid]
      · have hle : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        have heq : (prefixProj (k + 1) hk :
            EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (k + 1))) =
            prefixProj (k + 1) hle ∘ initProj := by ext y i; rfl
        calc
          prefixProj (k + 1) hk (knotheMap (n + 1) μ ν x)
              = prefixProj (k + 1) hle (initProj (knotheMap (n + 1) μ ν x)) := by
                  rw [prefixProj_comp_initProj]
          _ = prefixProj (k + 1) hle
                (knotheMap n (μ.map initProj) (ν.map initProj) (initProj x)) := by
                  rw [initProj_knotheMap]
          _ = knotheMap (k + 1) ((μ.map initProj).map (prefixProj (k + 1) hle))
                ((ν.map initProj).map (prefixProj (k + 1) hle))
                (prefixProj (k + 1) hle (initProj x)) :=
                  prefixProj_knotheMap hle _ _ _
          _ = knotheMap (k + 1) (μ.map (prefixProj (k + 1) hk))
                (ν.map (prefixProj (k + 1) hk)) (prefixProj (k + 1) hk x) := by
                  rw [Measure.map_map (prefixProj (k + 1) hle).continuous.measurable
                    initProj.continuous.measurable,
                    Measure.map_map (prefixProj (k + 1) hle).continuous.measurable
                    initProj.continuous.measurable,
                    ← heq, prefixProj_comp_initProj]

/-- Pushing `knotheCoupling d μ ν` forward along `(prefixProj k hk, prefixProj k hk)` yields
`knotheCoupling k (μ.map (prefixProj k hk)) (ν.map (prefixProj k hk))`. -/
theorem map_prefixProj_knotheCoupling {d : ℕ} (k : ℕ) (hk : k ≤ d)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    (knotheCoupling d μ ν).map (Prod.map (prefixProj k hk) (prefixProj k hk)) =
      knotheCoupling k (μ.map (prefixProj k hk)) (ν.map (prefixProj k hk)) := by
  have hmProd : Measurable (Prod.map (prefixProj k hk) (prefixProj k hk)) :=
    (prefixProj k hk).continuous.measurable.prodMap (prefixProj k hk).continuous.measurable
  have hmMap : Measurable fun x ↦ (x, knotheMap d μ ν x) :=
    measurable_id.prodMk (measurable_knotheMap d μ ν)
  have hmSub : Measurable fun y ↦
      (y, knotheMap k (μ.map (prefixProj k hk)) (ν.map (prefixProj k hk)) y) :=
    measurable_id.prodMk (measurable_knotheMap k _ _)
  rw [knotheCoupling_def, Measure.map_map hmProd hmMap, knotheCoupling_def,
    Measure.map_map hmSub (prefixProj k hk).continuous.measurable]
  refine congrArg (fun f ↦ μ.map f) ?_
  ext x i
  · rfl
  · simp [prefixProj_knotheMap]

/-- **Triangularity of `knotheMap`**: the `i`-th coordinate of `knotheMap d μ ν x` depends only on
the prefix `(x j)_{j ≤ i}`. -/
theorem knotheMap_triangular :
    ∀ (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      (i : Fin d) (x x' : EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin d, j ≤ i → x j = x' j) → knotheMap d μ ν x i = knotheMap d μ ν x' i
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | n + 1, μ, ν, i, x, x', h => by
      revert h
      refine Fin.lastCases ?_ ?_ i
      · intro h
        have hxx' : x = x' := by ext j; exact h j (Fin.le_last j)
        rw [hxx']
      · intro j hj
        have hpref : ∀ l : Fin n, l ≤ j → initProj x l = initProj x' l := fun l hlj ↦
          hj l.castSucc (Fin.castSucc_le_castSucc_iff.mpr hlj)
        simpa only [← initProj_apply, initProj_knotheMap] using
          knotheMap_triangular n (μ.map initProj) (ν.map initProj) j
            (initProj x) (initProj x') hpref

/-- Monotonicity of `knotheMap (n + 1)` in the last coordinate when the prefix agrees and both
conditional CDF values lie in `(0, 1)`. -/
lemma knotheMap_succ_last_monotone {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x x' : EuclideanSpace ℝ (Fin (n + 1))}
    (hinit : initProj x = initProj x') (hle : lastProj x ≤ lastProj x')
    (hpos : 0 < cdf (condDistrib lastProj initProj μ (initProj x)) (lastProj x))
    (hlt : cdf (condDistrib lastProj initProj μ (initProj x')) (lastProj x') < 1) :
    lastProj (knotheMap (n + 1) μ ν x) ≤ lastProj (knotheMap (n + 1) μ ν x') := by
  rw [knotheMap_succ_apply, knotheMap_succ_apply, lastProj_splitLastEquiv_symm,
    lastProj_splitLastEquiv_symm, hinit]
  set μCond := condDistrib lastProj initProj μ (initProj x')
  set νCond := condDistrib lastProj initProj ν
    (knotheMap n (μ.map initProj) (ν.map initProj) (initProj x'))
  have h1 : cdf μCond (lastProj x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by simpa [μCond, hinit] using hpos, (monotone_cdf μCond hle).trans_lt hlt⟩
  have h2 : cdf μCond (lastProj x') ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by simpa [μCond, hinit] using hpos : 0 < cdf μCond (lastProj x)).trans_le
      (monotone_cdf μCond hle), hlt⟩
  exact Measure.monotoneOn_quantile νCond h1 h2 (monotone_cdf μCond hle)

/-- **Coordinatewise monotonicity of `knotheMap`**: if `x` and `x'` share the prefix `< i` with
`x i ≤ x' i` and both `i`-th conditional CDF values lie in `(0, 1)`, then
`knotheMap d μ ν x i ≤ knotheMap d μ ν x' i`. -/
theorem knotheMap_monotone_last {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {i : Fin d} {x x' : EuclideanSpace ℝ (Fin d)}
    (hpref : ∀ j : Fin d, j < i → x j = x' j) (hle : x i ≤ x' i)
    (hpos : 0 < cdf (condDistrib lastProj initProj
      (μ.map (prefixProj (i.1 + 1) i.isLt))
      (prefixProj i.1 i.isLt.le x)) (x i))
    (hlt : cdf (condDistrib lastProj initProj
      (μ.map (prefixProj (i.1 + 1) i.isLt))
      (prefixProj i.1 i.isLt.le x')) (x' i) < 1) :
    knotheMap d μ ν x i ≤ knotheMap d μ ν x' i := by
  let μi := μ.map (prefixProj (i.1 + 1) i.isLt)
  let νi := ν.map (prefixProj (i.1 + 1) i.isLt)
  let xi := prefixProj (i.1 + 1) i.isLt x
  let xi' := prefixProj (i.1 + 1) i.isLt x'
  have hidx : Fin.castLE i.isLt (Fin.last i.1) = i := Fin.ext rfl
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin d),
      knotheMap d μ ν y i =
        lastProj (knotheMap (i.1 + 1) μi νi (prefixProj (i.1 + 1) i.isLt y)) := fun y ↦ by
    rw [← prefixProj_knotheMap i.isLt, lastProj_apply, prefixProj_apply, hidx]
  rw [hcoord x, hcoord x']
  have hinit : initProj xi = initProj xi' := by
    ext j; simp only [xi, xi', initProj_apply, prefixProj_apply]
    exact hpref ⟨j.1, lt_trans j.isLt i.isLt⟩ (Fin.mk_lt_mk.mpr j.isLt)
  have hlast_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      lastProj (prefixProj (i.1 + 1) i.isLt y) = y i := fun y ↦ by
    rw [lastProj_apply, prefixProj_apply, hidx]
  have hlast : lastProj xi ≤ lastProj xi' := by simpa only [xi, xi', hlast_eq] using hle
  have hpi : initProj xi = prefixProj i.1 i.isLt.le x := by ext j; rfl
  have hpi' : initProj xi' = prefixProj i.1 i.isLt.le x' := by ext j; rfl
  have hpos' : 0 < cdf (condDistrib lastProj initProj μi (initProj xi)) (lastProj xi) := by
    simpa only [μi, hpi, xi, hlast_eq] using hpos
  have hlt' : cdf (condDistrib lastProj initProj μi (initProj xi')) (lastProj xi') < 1 := by
    simpa only [μi, hpi', xi', hlast_eq] using hlt
  exact knotheMap_succ_last_monotone μi νi hinit hlast hpos' hlt'

/-! ### Pushforward and almost-everywhere invertibility -/

private lemma map_quantile_cdf_eq {ρ σ : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] [NullSingletonClass ρ] :
    ρ.map (fun z ↦ σ.quantile (cdf ρ z)) = σ := by
  have hIoo : (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) =
      volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [show (fun z ↦ σ.quantile (cdf ρ z)) = σ.quantile ∘ cdf ρ from rfl,
    ← Measure.map_map (Measure.measurable_quantile σ) (monotone_cdf ρ).measurable,
    Measure.cdf_map_eq_volume_restrict ρ, hIoo, Measure.map_quantile_volume_Ioo σ]

/-- Under `μ ≪ volume`, `knotheMap d μ ν` pushes forward `μ` to `ν`. -/
theorem map_knotheMap_eq_of_absolutelyContinuous :
    ∀ {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ ≪ volume → μ.map (knotheMap d μ ν) = ν
  | 0, μ, ν, _, _, _ => by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
          simpa [Subsingleton.elim y x] using hx
        rw [hs, Measure.map_apply (measurable_knotheMap 0 μ ν) MeasurableSet.univ,
          preimage_univ, measure_univ, measure_univ]
  | n + 1, μ, ν, _, _, hμ => by
      let μInit := μ.map initProj
      let νInit := ν.map initProj
      have hIH := map_knotheMap_eq_of_absolutelyContinuous μInit νInit
        (map_initProj_absolutelyContinuous hμ)
      let κμ := condDistrib lastProj initProj μ
      let κν := condDistrib lastProj initProj ν
      let Tn := knotheMap n μInit νInit
      let F : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
        fun p ↦ (Tn p.1, (κν (Tn p.1)).quantile (cdf (κμ p.1) p.2))
      have hF : Measurable F := by
        have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Tn p.1 :=
          (measurable_knotheMap n μInit νInit).comp measurable_fst
        have h2 := measurable_cdf_family κμ κμ.measurable (fun _ ↦ inferInstance)
        have h3 := (measurable_quantile_family κν κν.measurable (fun _ ↦ inferInstance)).comp
          (h1.prodMk h2)
        exact h1.prodMk h3
      have hcomp_eq : (splitLastEquiv n : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin n) × ℝ) ∘ knotheMap (n + 1) μ ν = F ∘ splitLastEquiv n := by
        funext x
        refine Prod.ext ?_ ?_
        · simp [F, Tn, μInit, νInit, initProj_knotheMap]
        · dsimp only [Function.comp_apply, F, Tn, κμ, κν, μInit, νInit]
          rw [splitLastEquiv_apply, splitLastEquiv_apply, knotheMap_succ_apply,
            lastProj_splitLastEquiv_symm]
      have hmap : (fun a ↦ (initProj a, lastProj a)) = splitLastEquiv n := rfl
      have hdisμ : μInit ⊗ₘ κμ = μ.map (splitLastEquiv n) := by
        rw [← hmap]
        exact compProd_map_condDistrib (μ := μ) initProj.continuous.measurable.aemeasurable
          lastProj.continuous.measurable.aemeasurable
      have hdisν : νInit ⊗ₘ κν = ν.map (splitLastEquiv n) := by
        rw [← hmap]
        exact compProd_map_condDistrib (μ := ν) initProj.continuous.measurable.aemeasurable
          lastProj.continuous.measurable.aemeasurable
      have hsplit : (μ.map (knotheMap (n + 1) μ ν)).map (splitLastEquiv n) =
          ν.map (splitLastEquiv n) := by
        rw [Measure.map_map (splitLastEquiv n).continuous.measurable
          (measurable_knotheMap (n + 1) μ ν), hcomp_eq,
          ← Measure.map_map hF (splitLastEquiv n).continuous.measurable, ← hdisμ, ← hdisν]
        ext S hS
        rw [Measure.map_apply hF hS, Measure.compProd_apply (hF hS), Measure.compProd_apply hS]
        have hae : (fun x' ↦ κμ x' (Prod.mk x' ⁻¹' (F ⁻¹' S))) =ᵐ[μInit]
            fun x' ↦ κν (Tn x') (Prod.mk (Tn x') ⁻¹' S) := by
          filter_upwards [ae_nullSingletonClass_condDistrib_lastProj hμ] with x' hx'
          have hpre : Prod.mk x' ⁻¹' (F ⁻¹' S) =
              (fun z ↦ (κν (Tn x')).quantile (cdf (κμ x') z)) ⁻¹' (Prod.mk (Tn x') ⁻¹' S) := rfl
          have hm1d : Measurable fun z : ℝ ↦ (κν (Tn x')).quantile (cdf (κμ x') z) :=
            (Measure.measurable_quantile (κν (Tn x'))).comp (monotone_cdf (κμ x')).measurable
          rw [hpre, ← Measure.map_apply hm1d (measurable_prodMk_left hS), map_quantile_cdf_eq]
        rw [lintegral_congr_ae hae,
          ← lintegral_map (Kernel.measurable_kernel_prodMk_left hS)
            (measurable_knotheMap n μInit νInit), hIH]
      have hinj : ∀ ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin (n + 1))),
          ρ₁.map (splitLastEquiv n) = ρ₂.map (splitLastEquiv n) → ρ₁ = ρ₂ := by
        intro ρ₁ ρ₂ heq
        have hinv : ∀ ρ : Measure (EuclideanSpace ℝ (Fin (n + 1))),
            (ρ.map (splitLastEquiv n)).map (splitLastEquiv n).symm = ρ := fun ρ ↦ by
          rw [Measure.map_map (splitLastEquiv n).symm.continuous.measurable
            (splitLastEquiv n).continuous.measurable]
          have hid : (splitLastEquiv n).symm ∘ (splitLastEquiv n) = id :=
            funext (splitLastEquiv n).symm_apply_apply
          rw [hid, Measure.map_id]
        rw [← hinv ρ₁, ← hinv ρ₂, heq]
      exact hinj _ _ hsplit

/-- Under `μ ≪ volume`, `knotheCoupling d μ ν` is a coupling of `μ` and `ν`. -/
theorem isCoupling_knotheCoupling {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ volume) :
    IsCoupling (knotheCoupling d μ ν) μ ν := by
  rw [knotheCoupling_def]
  exact isCoupling_map_prodMk_of_aemeasurable measurable_id.aemeasurable
    (measurable_knotheMap d μ ν).aemeasurable Measure.map_id
    (map_knotheMap_eq_of_absolutelyContinuous μ ν hμ)

/-- When both `μ ≪ volume` and `ν ≪ volume`, the reverse Knothe-Rosenblatt map
`knotheMap d ν μ` is a `μ`-almost-everywhere left inverse of `knotheMap d μ ν`. -/
theorem knotheMap_symm_comp_ae_eq_id :
    ∀ {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ ≪ volume → ν ≪ volume →
      (fun x ↦ knotheMap d ν μ (knotheMap d μ ν x)) =ᵐ[μ] id
  | 0, _, _, _, _, _, _ => ae_of_all _ fun x ↦ Subsingleton.elim _ x
  | n + 1, μ, ν, _, _, hμ, hν => by
      let μInit := μ.map initProj
      let νInit := ν.map initProj
      let Tn := knotheMap n μInit νInit
      let Sn := knotheMap n νInit μInit
      let κμ := condDistrib lastProj initProj μ
      let κν := condDistrib lastProj initProj ν
      have hμInit : μInit ≪ volume := map_initProj_absolutelyContinuous hμ
      have hIH : (fun x' ↦ Sn (Tn x')) =ᵐ[μInit] id :=
        knotheMap_symm_comp_ae_eq_id μInit νInit hμInit (map_initProj_absolutelyContinuous hν)
      have hPush : μInit.map Tn = νInit :=
        map_knotheMap_eq_of_absolutelyContinuous μInit νInit hμInit
      have hν_ae : ∀ᵐ y' ∂(μInit.map Tn), NullSingletonClass (κν y') := by
        rw [hPush]
        exact ae_nullSingletonClass_condDistrib_lastProj hν
      have hNullν : ∀ᵐ x' ∂μInit, NullSingletonClass (κν (Tn x')) :=
        ae_of_ae_map (measurable_knotheMap n μInit νInit).aemeasurable hν_ae
      let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun p ↦
        (Sn (Tn p.1), (κμ (Sn (Tn p.1))).quantile
          (cdf (κν (Tn p.1)) ((κν (Tn p.1)).quantile (cdf (κμ p.1) p.2))))
      have hG : Measurable G := by
        have hTn : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Tn p.1 :=
          (measurable_knotheMap n μInit νInit).comp measurable_fst
        have hSnTn : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Sn (Tn p.1) :=
          (measurable_knotheMap n νInit μInit).comp hTn
        have hcdf1 := measurable_cdf_family κμ κμ.measurable (fun _ ↦ inferInstance)
        have hq1 := (measurable_quantile_family κν κν.measurable
          (fun _ ↦ inferInstance)).comp (hTn.prodMk hcdf1)
        have hcdf2 := (measurable_cdf_family κν κν.measurable
          (fun _ ↦ inferInstance)).comp (hTn.prodMk hq1)
        have hq2 := (measurable_quantile_family κμ κμ.measurable
          (fun _ ↦ inferInstance)).comp (hSnTn.prodMk hcdf2)
        exact hSnTn.prodMk hq2
      have hae_comp : ∀ᵐ p ∂(μInit ⊗ₘ κμ), G p = p := by
        refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun hG measurable_id) ?_
        filter_upwards [hIH, ae_nullSingletonClass_condDistrib_lastProj hμ, hNullν] with
          x' hx' hx'_null hy'_null
        have h1 : ∀ᵐ z ∂(κμ x'),
            cdf (κν (Tn x')) ((κν (Tn x')).quantile (cdf (κμ x') z)) = cdf (κμ x') z :=
          ae_of_ae_map (monotone_cdf (κμ x')).measurable.aemeasurable
            (by rw [Measure.cdf_map_eq_volume_restrict (κμ x')]
                exact Measure.cdf_quantile_ae (κν (Tn x')))
        filter_upwards [h1, Measure.quantile_cdf_ae (κμ x')] with z hz1 hz2
        simp only [id_eq] at hx' hz2
        refine Prod.ext hx' ?_
        dsimp only [G]
        rw [hx', hz1, hz2]
      have hmap : (fun a ↦ (initProj a, lastProj a)) = splitLastEquiv n := rfl
      have hdisμ : μInit ⊗ₘ κμ = μ.map (splitLastEquiv n) := by
        rw [← hmap]
        exact compProd_map_condDistrib (μ := μ) initProj.continuous.measurable.aemeasurable
          lastProj.continuous.measurable.aemeasurable
      rw [hdisμ] at hae_comp
      filter_upwards [ae_of_ae_map (splitLastEquiv n).continuous.measurable.aemeasurable
        hae_comp] with x hx
      have hcomp : splitLastEquiv n (knotheMap (n + 1) ν μ (knotheMap (n + 1) μ ν x)) =
          G (splitLastEquiv n x) := by
        refine Prod.ext ?_ ?_
        · simp [G, Sn, Tn, μInit, νInit, initProj_knotheMap]
        · dsimp only [G, Sn, Tn, κμ, κν, μInit, νInit]
          rw [splitLastEquiv_apply, knotheMap_succ_apply ν μ, lastProj_splitLastEquiv_symm,
            initProj_knotheMap, knotheMap_succ_apply μ ν, lastProj_splitLastEquiv_symm]
          rfl
      apply (splitLastEquiv n).injective
      rw [hcomp, hx]
      rfl

/-- Symmetry of `knotheCoupling`: under `μ ≪ volume` and `ν ≪ volume`, swapping coordinates of
`knotheCoupling d μ ν` gives `knotheCoupling d ν μ`. -/
theorem knotheCoupling_swap {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    (knotheCoupling d μ ν).map Prod.swap = knotheCoupling d ν μ := by
  have hm1 : Measurable fun x ↦ (x, knotheMap d μ ν x) :=
    measurable_id.prodMk (measurable_knotheMap d μ ν)
  have hm2 : Measurable fun y ↦ (y, knotheMap d ν μ y) :=
    measurable_id.prodMk (measurable_knotheMap d ν μ)
  have hpush : μ.map (knotheMap d μ ν) = ν :=
    map_knotheMap_eq_of_absolutelyContinuous μ ν hμ
  have hrhs : knotheCoupling d ν μ =
      (μ.map (knotheMap d μ ν)).map (fun y ↦ (y, knotheMap d ν μ y)) := by
    rw [hpush, knotheCoupling_def]
  rw [knotheCoupling_def, Measure.map_map measurable_swap hm1, hrhs,
    Measure.map_map hm2 (measurable_knotheMap d μ ν)]
  refine Measure.map_congr ?_
  filter_upwards [knotheMap_symm_comp_ae_eq_id μ ν hμ hν] with x hx
  exact Prod.ext rfl hx.symm

end Papers.arxiv_2110_10932
