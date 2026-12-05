module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.BorsukUlam.KuhnParity
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2108_03057.QuantitativeInvariants

/-!
# Hobby–Rice Equal-Measure Bisection on `[0, 1]`

Formalizes the Hobby–Rice equal-measure bisection lemma on measurable subsets of `[0, 1]`
via the Borsuk–Ulam theorem (`AntipodalSphere.borsukUlamFor`), used as the inductive splitting
step in Hagler and Stegall's dyadic tree construction (`[HS, Lemma 3]`, cited in Chen, Kania,
and Ruan, `arXiv:2108.03057`, Section 3, Step 3 and Step 5).

## Main declarations

- `Papers.arxiv_2108_03057.unitIntervalMeasure`: Lebesgue measure restricted to
  `unitInterval` (`[0, 1] ⊆ ℝ`).
- `Papers.arxiv_2108_03057.hobbyRice_bisection`: Hobby–Rice equal-measure bisection of
  measurable subsets of `[0, 1]` against any finite family of integrable functions.

## Source correspondence

- `main.tex` (Section 3, lines 346–356 and line 427): invokes
  `[HS, Lemma 3]`, whose inductive splitting step is Hobby–Rice bisection.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_03057

/-! ### Canonical measure on `[0, 1]` -/

/-- Lebesgue measure restricted to `unitInterval` (`[0, 1] ⊆ ℝ`). -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (unitInterval : Set ℝ)

/-- Defining formula for `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (unitInterval : Set ℝ) := rfl

/-- Total `unitIntervalMeasure` of `Set.univ` is `1`. -/
theorem unitIntervalMeasure_univ : unitIntervalMeasure univ = 1 := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply_univ]
  have hunit : (unitInterval : Set ℝ) = Icc (0 : ℝ) 1 := rfl
  rw [hunit, Real.volume_Icc]; norm_num

/-! ### Hobby–Rice equal-measure bisection via Borsuk–Ulam -/

section HobbyRice

private lemma tendsto_setIntegral_of_tendsto_measure_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Integrable g μ) {ι : Type*} {l : Filter ι} {S : ι → Set ℝ}
    (hS_meas : ∀ i, MeasurableSet (S i)) (hS : Tendsto (fun i ↦ μ (S i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ t in S i, g t ∂μ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let trunc : ℕ → ℝ → ℝ := fun K t ↦ max (-(K : ℝ)) (min (K : ℝ) (g t))
  have htrunc_meas : ∀ K : ℕ, AEStronglyMeasurable (trunc K) μ := fun K ↦
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hg.1)
  have htrunc_abs_le : ∀ K : ℕ, ∀ t : ℝ, |trunc K t| ≤ min (K : ℝ) |g t| := fun K t ↦ by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K; dsimp [trunc]; rw [abs_le]
    refine ⟨?_, le_min (max_le (by linarith) (min_le_left _ _))
      (max_le (by linarith [abs_nonneg (g t)]) ((min_le_right _ _).trans (le_abs_self _)))⟩
    rcases le_total 0 (g t) with h0 | h0
    · have hmin : 0 ≤ min (K : ℝ) |g t| := le_min hK (abs_nonneg _)
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
    · rw [abs_of_nonpos h0]; rcases le_total (-(K : ℝ)) (g t) with hKg | hKg
      · rw [min_eq_right (by linarith)]
        exact le_max_of_le_right (le_min (by linarith) (by linarith))
      · rw [min_eq_left (by linarith)]; exact le_max_left _ _
  have htrunc_bound : ∀ K : ℕ, ∀ t : ℝ, ‖g t - trunc K t‖ ≤ 2 * ‖g t‖ := fun K t ↦ by
    simp only [Real.norm_eq_abs]; calc |g t - trunc K t| ≤ |g t| + |trunc K t| := abs_sub _ _
      _ ≤ |g t| + |g t| := add_le_add_right ((htrunc_abs_le K t).trans (min_le_right _ _)) _
      _ = 2 * |g t| := by ring
  have htrunc_lim : ∀ t : ℝ, Tendsto (fun K : ℕ ↦ ‖g t - trunc K t‖) atTop (𝓝 0) := fun t ↦ by
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge |g t|
    refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
    have hK_real : |g t| ≤ (K : ℝ) := hK₀.trans (Nat.cast_le.mpr hK)
    simp [trunc, min_eq_right (le_of_abs_le hK_real), max_eq_right (neg_le_of_abs_le hK_real)]
  have hdom : Tendsto (fun K : ℕ ↦ ∫ t, ‖g t - trunc K t‖ ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ (2 : ℝ) * ‖g t‖)
      (Eventually.of_forall fun K ↦ (hg.1.sub (htrunc_meas K)).norm)
      (Eventually.of_forall fun K ↦ Eventually.of_forall fun t ↦ by
        simpa [norm_norm] using htrunc_bound K t)
      (hg.norm.const_mul 2) (Eventually.of_forall htrunc_lim)
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hdom (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hK
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hmeas_ev : ∀ᶠ i in l, (μ (S i)).toReal < (ε / 2) / ((K : ℝ) + 1) := by
    have htoReal : Tendsto (fun i ↦ (μ (S i)).toReal) l (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞).toReal = 0 := rfl; rw [← h0]
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hS
    exact (Metric.tendsto_nhds.mp htoReal ((ε / 2) / ((K : ℝ) + 1))
      (div_pos (half_pos hε) hK1)).mono fun i hi ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hi
  refine hmeas_ev.mono fun i hi ↦ ?_; rw [Real.dist_eq, sub_zero]
  have htrunc_int : Integrable (trunc K) μ := hg.norm.mono' (htrunc_meas K)
    (Eventually.of_forall fun t ↦ by
      simp only [Real.norm_eq_abs]; exact (htrunc_abs_le K t).trans (min_le_right _ _))
  have hsplit : ∫ t in S i, g t ∂μ =
      (∫ t in S i, (g t - trunc K t) ∂μ) + (∫ t in S i, trunc K t ∂μ) := by
    have hsub_eq : (fun t ↦ g t - trunc K t) = g - trunc K := rfl
    rw [hsub_eq, ← integral_add (hg.sub htrunc_int).integrableOn htrunc_int.integrableOn]
    congr 1; ext t; exact (sub_add_cancel _ _).symm
  have hb1 : ‖∫ t in S i, (g t - trunc K t) ∂μ‖ ≤ ∫ t, ‖g t - trunc K t‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans (setIntegral_le_integral (hg.sub htrunc_int).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _))
  have hb2 : ‖∫ t in S i, trunc K t ∂μ‖ ≤ ((K : ℝ) + 1) * (μ (S i)).toReal := by
    calc ‖∫ t in S i, trunc K t ∂μ‖ ≤ ∫ t in S i, ‖trunc K t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S i, ((K : ℝ) + 1) ∂μ := setIntegral_mono_on htrunc_int.norm.integrableOn
          (integrableOn_const (measure_ne_top μ (S i))) (hS_meas i) fun t _ ↦ by
            rw [Real.norm_eq_abs]; linarith [(htrunc_abs_le K t).trans (min_le_left _ _)]
      _ = ((K : ℝ) + 1) * (μ (S i)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  calc ‖∫ t in S i, g t ∂μ‖
      ≤ ‖∫ t in S i, (g t - trunc K t) ∂μ‖ + ‖∫ t in S i, trunc K t ∂μ‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ < ε / 2 + ((K : ℝ) + 1) * ((ε / 2) / ((K : ℝ) + 1)) :=
        add_lt_add (hb1.trans_lt hK) (hb2.trans_lt (mul_lt_mul_of_pos_left hi hK1))
    _ = ε := by rw [mul_div_cancel₀ _ hK1.ne', add_halves]

private noncomputable def cumMeasure (E : Set ℝ) (t : ℝ) : ℝ :=
  (unitIntervalMeasure (E ∩ Iic t)).toReal / (unitIntervalMeasure E).toReal

private lemma cumMeasure_nonneg (E : Set ℝ) (t : ℝ) : 0 ≤ cumMeasure E t :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma cumMeasure_le_one {E : Set ℝ} (hE_pos : 0 < (unitIntervalMeasure E).toReal) (t : ℝ) :
    cumMeasure E t ≤ 1 := by
  rw [cumMeasure, div_le_one hE_pos]
  exact ENNReal.toReal_mono (measure_ne_top unitIntervalMeasure E) (measure_mono inter_subset_left)

private lemma cumMeasure_mono (E : Set ℝ) : Monotone (cumMeasure E) := fun _ _ hst ↦
  div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top unitIntervalMeasure _)
    (measure_mono (inter_subset_inter_right E (Iic_subset_Iic.mpr hst)))) ENNReal.toReal_nonneg

private lemma cumMeasure_zero {E : Set ℝ} (hE_sub : E ⊆ unitInterval) : cumMeasure E 0 = 0 := by
  have hsub : E ∩ Iic (0 : ℝ) ⊆ ({0} : Set ℝ) := fun t ⟨htE, ht0⟩ ↦
    mem_singleton_iff.mpr (le_antisymm ht0 (hE_sub htE).1)
  rw [cumMeasure, measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero, zero_div]

private lemma cumMeasure_one {E : Set ℝ} (hE_sub : E ⊆ unitInterval)
    (hE_pos : 0 < (unitIntervalMeasure E).toReal) : cumMeasure E 1 = 1 := by
  rw [cumMeasure, inter_eq_left.mpr fun t ht ↦ (hE_sub ht).2, div_self hE_pos.ne']

private lemma continuous_cumMeasure {E : Set ℝ} (hE_meas : MeasurableSet E) :
    Continuous (cumMeasure E) := by
  let g : ℝ → ℝ := fun t ↦ (unitIntervalMeasure (E ∩ Iic t)).toReal
  have hg_mono : Monotone g := fun _ _ hst ↦ ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (inter_subset_inter_right E (Iic_subset_Iic.mpr hst)))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro t₀
    have hstep_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ one_div_pos.mpr (by positivity)
    have hstep_le : ∀ {m n : ℕ}, m ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := fun hmn ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hright : ContinuousWithinAt g (Ici t₀) t₀ := by
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      let A : ℕ → Set ℝ := fun n ↦ E ∩ Iic (t₀ + 1 / ((n : ℝ) + 1))
      have hA_inter : (⋂ n : ℕ, A n) = E ∩ Iic t₀ := by
        ext t; simp only [A, mem_iInter, mem_inter_iff, mem_Iic]
        refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩,
          fun ⟨htE, ht0⟩ n ↦ ⟨htE, by linarith [hstep_pos n]⟩⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        have h1 : 1 < δ * (N : ℝ) := (div_lt_iff₀' hδ).mp hN
        have hstep : 1 / ((N : ℝ) + 1) < δ := by rw [div_lt_iff₀ (by positivity)]; linarith
        linarith [(h N).2]
      have hA_lim : Tendsto (fun n : ℕ ↦ g (t₀ + 1 / ((n : ℝ) + 1))) atTop (𝓝 (g t₀)) := by
        have hm := tendsto_measure_iInter_atTop (s := A)
          (fun n ↦ (hE_meas.inter measurableSet_Iic).nullMeasurableSet)
          (fun m n hmn ↦ inter_subset_inter_right E
            (Iic_subset_Iic.mpr (by linarith [hstep_le hmn])))
          ⟨0, measure_ne_top unitIntervalMeasure _⟩
        rw [hA_inter] at hm
        exact (ENNReal.continuousAt_toReal (measure_ne_top unitIntervalMeasure _)).tendsto.comp hm
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hA_lim ε hε).exists
      refine ⟨1 / ((N : ℝ) + 1), hstep_pos N, fun t ht_mem ht_dist ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_mem)] at ht_dist
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg_mono ht_mem))]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg_mono (by linarith [hstep_pos N])))] at hN
      linarith [hg_mono (by linarith : t ≤ t₀ + 1 / ((N : ℝ) + 1))]
    have hleft : ContinuousWithinAt g (Iic t₀) t₀ := by
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      let B : ℕ → Set ℝ := fun n ↦ E ∩ Iic (t₀ - 1 / ((n : ℝ) + 1))
      have hB_union : (⋃ n : ℕ, B n) = E ∩ Iio t₀ := by
        ext t; simp only [B, mem_iUnion, mem_inter_iff, mem_Iic, mem_Iio]
        refine ⟨fun ⟨n, htE, htn⟩ ↦ ⟨htE, by linarith [hstep_pos n]⟩, fun ⟨htE, ht0⟩ ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t₀ - t))
        have h1 : 1 < (t₀ - t) * (N : ℝ) := (div_lt_iff₀' (sub_pos.mpr ht0)).mp hN
        have hstep : 1 / ((N : ℝ) + 1) < t₀ - t := by rw [div_lt_iff₀ (by positivity)]; linarith
        exact ⟨N, htE, by linarith⟩
      have hB_meas_eq : unitIntervalMeasure (E ∩ Iio t₀) = unitIntervalMeasure (E ∩ Iic t₀) := by
        refine le_antisymm (measure_mono (inter_subset_inter_right E Iio_subset_Iic_self)) ?_
        have hsub : E ∩ Iic t₀ ⊆ (E ∩ Iio t₀) ∪ {t₀} := fun t ⟨htE, htle⟩ ↦
          (lt_or_eq_of_le htle).elim (fun hlt ↦ Or.inl ⟨htE, hlt⟩) Or.inr
        calc unitIntervalMeasure (E ∩ Iic t₀)
            ≤ unitIntervalMeasure ((E ∩ Iio t₀) ∪ {t₀}) := measure_mono hsub
          _ ≤ unitIntervalMeasure (E ∩ Iio t₀) + unitIntervalMeasure {t₀} := measure_union_le _ _
          _ = unitIntervalMeasure (E ∩ Iio t₀) := by rw [measure_singleton, add_zero]
      have hB_lim : Tendsto (fun n : ℕ ↦ g (t₀ - 1 / ((n : ℝ) + 1))) atTop (𝓝 (g t₀)) := by
        have hm := tendsto_measure_iUnion_atTop (μ := unitIntervalMeasure) (s := B)
          (fun m n hmn ↦ inter_subset_inter_right E
            (Iic_subset_Iic.mpr (by linarith [hstep_le hmn])))
        rw [hB_union, hB_meas_eq] at hm
        exact (ENNReal.continuousAt_toReal (measure_ne_top unitIntervalMeasure _)).tendsto.comp hm
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hB_lim ε hε).exists
      refine ⟨1 / ((N : ℝ) + 1), hstep_pos N, fun t ht_mem ht_dist ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_mem), neg_sub] at ht_dist
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hg_mono ht_mem)), neg_sub]
      rw [Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hg_mono (by linarith [hstep_pos N]))), neg_sub] at hN
      linarith [hg_mono (by linarith : t₀ - 1 / ((N : ℝ) + 1) ≤ t)]
    have hunion : ContinuousWithinAt g (Iic t₀ ∪ Ici t₀) t₀ := hleft.union hright
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
  exact hg_cont.div_const _

private lemma measure_inter_preimage_Iic {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ unitInterval) (hE_pos : 0 < (unitIntervalMeasure E).toReal)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    unitIntervalMeasure (E ∩ (cumMeasure E) ⁻¹' Iic u) =
      ENNReal.ofReal (u * (unitIntervalMeasure E).toReal) := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · have huniv : (cumMeasure E) ⁻¹' Iic (1 : ℝ) = univ :=
      eq_univ_of_forall fun t ↦ cumMeasure_le_one hE_pos t
    rw [huniv, inter_univ, one_mul, ENNReal.ofReal_toReal (measure_ne_top unitIntervalMeasure E)]
  · let S : Set ℝ := {t : ℝ | cumMeasure E t ≤ u}
    have hS_ne : S.Nonempty := ⟨0, by simpa [S, cumMeasure_zero hE_sub] using hu0⟩
    have hle_one : ∀ t ∈ S, t ≤ 1 := fun t ht ↦ by
      by_contra hgt; push Not at hgt
      have hle : 1 ≤ cumMeasure E t :=
        (cumMeasure_one hE_sub hE_pos).symm.trans_le (cumMeasure_mono E hgt.le)
      linarith [show cumMeasure E t ≤ u from ht]
    have hS_bdd : BddAbove S := ⟨1, hle_one⟩
    set t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S :=
      (isClosed_le (continuous_cumMeasure hE_meas) continuous_const).csSup_mem hS_ne hS_bdd
    have ht₀_le_one : t₀ ≤ 1 := csSup_le hS_ne hle_one
    have ht₀_eq : cumMeasure E t₀ = u := by
      refine le_antisymm ht₀_mem ?_; by_contra hlt; push Not at hlt
      have hivt : u ∈ Icc (cumMeasure E t₀) (cumMeasure E 1) := by
        rw [cumMeasure_one hE_sub hE_pos]; exact ⟨hlt.le, hu_lt.le⟩
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc ht₀_le_one (continuous_cumMeasure hE_meas).continuousOn hivt
      rw [le_antisymm (le_csSup hS_bdd hs_eq.le) hs_mem.1] at hs_eq; linarith
    have hpre : (cumMeasure E) ⁻¹' Iic u = Iic t₀ := by
      ext t; simp only [mem_preimage, mem_Iic]
      exact ⟨fun ht ↦ le_csSup hS_bdd ht, fun ht ↦ (cumMeasure_mono E ht).trans_eq ht₀_eq⟩
    have htoReal :
        (unitIntervalMeasure (E ∩ Iic t₀)).toReal = u * (unitIntervalMeasure E).toReal := by
      have hdiv := ht₀_eq; rw [cumMeasure, div_eq_iff hE_pos.ne'] at hdiv; exact hdiv
    rw [hpre, ← htoReal, ENNReal.ofReal_toReal (measure_ne_top unitIntervalMeasure _)]

private lemma measure_inter_preimage_Ioc {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ unitInterval) (hE_pos : 0 < (unitIntervalMeasure E).toReal)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    unitIntervalMeasure (E ∩ (cumMeasure E) ⁻¹' Ioc a b) =
      ENNReal.ofReal ((b - a) * (unitIntervalMeasure E).toReal) := by
  have hdiff : E ∩ (cumMeasure E) ⁻¹' Ioc a b =
      (E ∩ (cumMeasure E) ⁻¹' Iic b) \ (E ∩ (cumMeasure E) ⁻¹' Iic a) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioc, Set.mem_sdiff]
    exact ⟨fun ⟨htE, h1, h2⟩ ↦ ⟨⟨htE, h2⟩, fun ⟨_, h3⟩ ↦ not_le.mpr h1 h3⟩,
      fun ⟨⟨htE, h2⟩, hnot⟩ ↦ ⟨htE, lt_of_not_ge fun h3 ↦ hnot ⟨htE, h3⟩, h2⟩⟩
  have hsub : E ∩ (cumMeasure E) ⁻¹' Iic a ⊆ E ∩ (cumMeasure E) ⁻¹' Iic b :=
    inter_subset_inter_right E (preimage_mono (Iic_subset_Iic.mpr hab))
  have hm_a : MeasurableSet (E ∩ (cumMeasure E) ⁻¹' Iic a) :=
    hE_meas.inter ((continuous_cumMeasure hE_meas).measurable measurableSet_Iic)
  rw [hdiff, measure_sdiff hsub hm_a.nullMeasurableSet (measure_ne_top unitIntervalMeasure _),
    measure_inter_preimage_Iic hE_meas hE_sub hE_pos (ha0.trans hab) hb1,
    measure_inter_preimage_Iic hE_meas hE_sub hE_pos ha0 (hab.trans hb1),
    ← ENNReal.ofReal_sub _ (mul_nonneg ha0 ENNReal.toReal_nonneg), sub_mul]

private lemma measure_inter_preimage_Icc_zero {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ unitInterval) (hE_pos : 0 < (unitIntervalMeasure E).toReal)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    unitIntervalMeasure (E ∩ (cumMeasure E) ⁻¹' Icc 0 b) =
      ENNReal.ofReal (b * (unitIntervalMeasure E).toReal) := by
  have hpre : (cumMeasure E) ⁻¹' Icc 0 b = (cumMeasure E) ⁻¹' Iic b := by
    ext t; simp only [mem_preimage, mem_Icc, mem_Iic]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨cumMeasure_nonneg E t, h⟩⟩
  rw [hpre]; exact measure_inter_preimage_Iic hE_meas hE_sub hE_pos hb0 hb1

private noncomputable def cumSq {k : ℕ} (z : AntipodalSphere (k + 2)) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ j.1 < m), (z.1 j) ^ 2

private lemma continuous_cumSq {k : ℕ} (m : ℕ) :
    Continuous (fun z : AntipodalSphere (k + 2) ↦ cumSq z m) := by
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hj : Continuous (fun z : AntipodalSphere (k + 2) ↦ (z.1.ofLp j : ℝ)) :=
    ((continuous_apply j).comp
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin (k + 2) ↦ ℝ))).comp
      continuous_subtype_val
  exact hj.pow 2

private lemma cumSq_zero {k : ℕ} (z : AntipodalSphere (k + 2)) : cumSq z 0 = 0 := by simp [cumSq]

private lemma cumSq_top {k : ℕ} (z : AntipodalSphere (k + 2)) : cumSq z (k + 2) = 1 := by
  have hfilter : Finset.univ.filter (fun j : Fin (k + 2) ↦ j.1 < k + 2) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.2
  rw [cumSq, hfilter, AntipodalSphere.sum_sq_val]

private lemma cumSq_mono {k : ℕ} (z : AntipodalSphere (k + 2)) {m n : ℕ} (hmn : m ≤ n) :
    cumSq z m ≤ cumSq z n :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    (fun _ _ _ ↦ sq_nonneg _)

private lemma cumSq_nonneg {k : ℕ} (z : AntipodalSphere (k + 2)) (m : ℕ) : 0 ≤ cumSq z m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma cumSq_le_one {k : ℕ} (z : AntipodalSphere (k + 2)) {m : ℕ} (hm : m ≤ k + 2) :
    cumSq z m ≤ 1 :=
  (cumSq_mono z hm).trans_eq (cumSq_top z)

private lemma cumSq_succ {k : ℕ} (z : AntipodalSphere (k + 2)) (j : Fin (k + 2)) :
    cumSq z (j.1 + 1) = cumSq z j.1 + (z.1 j) ^ 2 := by
  have hsplit : Finset.univ.filter (fun l : Fin (k + 2) ↦ l.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun l : Fin (k + 2) ↦ l.1 < j.1)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cumSq, hsplit, Finset.sum_insert (by simp), add_comm]; rfl

private lemma cumSq_neg_gen {k : ℕ} (z : AntipodalSphere (k + 2)) (m : ℕ) :
    cumSq (Multiplicative.ofAdd (1 : ZMod 2) • z) m = cumSq z m := by
  simp only [cumSq, AntipodalSphere.val_smul_apply, zmod2Sign_gen, neg_mul, one_mul, neg_sq]

private noncomputable def hobbyRiceInterval {k : ℕ} (z : AntipodalSphere (k + 2))
    (j : Fin (k + 2)) : Set ℝ :=
  if j.1 = 0 then Icc 0 (cumSq z 1) else Ioc (cumSq z j.1) (cumSq z (j.1 + 1))

private lemma measurableSet_hobbyRiceInterval {k : ℕ} (z : AntipodalSphere (k + 2))
    (j : Fin (k + 2)) : MeasurableSet (hobbyRiceInterval z j) := by
  dsimp [hobbyRiceInterval]; split_ifs; exacts [measurableSet_Icc, measurableSet_Ioc]

private lemma hobbyRiceInterval_pairwiseDisjoint {k : ℕ} (z : AntipodalSphere (k + 2)) :
    Pairwise (Disjoint on hobbyRiceInterval z) := by
  intro (i : Fin (k + 2)) (j : Fin (k + 2)) hij
  wlog hlt : i < j
  · exact (this z hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hj0 : j.1 ≠ 0 := by omega
  have hmono : cumSq z (i.1 + 1) ≤ cumSq z j.1 := cumSq_mono z (Nat.succ_le_of_lt hlt)
  change Disjoint (hobbyRiceInterval z i) (hobbyRiceInterval z j)
  rw [Set.disjoint_left]; intro x hxi hxj
  dsimp [hobbyRiceInterval] at hxi hxj
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0] at hxj
  split_ifs at hxi with hi0
  · rw [hi0] at hmono; linarith [hxi.2, hxj.1]
  · linarith [hxi.2, hxj.1]

private lemma iUnion_hobbyRiceInterval {k : ℕ} (z : AntipodalSphere (k + 2)) :
    (⋃ j : Fin (k + 2), hobbyRiceInterval z j) = Icc 0 1 := by
  ext x; simp only [mem_iUnion, mem_Icc]; constructor
  · rintro ⟨j, hxj⟩; dsimp [hobbyRiceInterval] at hxj
    split_ifs at hxj with hj0
    · exact ⟨hxj.1, hxj.2.trans (cumSq_le_one z (by omega))⟩
    · exact ⟨(cumSq_nonneg z j.1).trans hxj.1.le, hxj.2.trans (cumSq_le_one z (by omega))⟩
  · rintro ⟨hx0, hx1⟩
    by_cases hx_first : x ≤ cumSq z 1
    · exact ⟨⟨0, by omega⟩, by simp [hobbyRiceInterval, hx0, hx_first]⟩
    · push Not at hx_first
      have hle_top : x ≤ cumSq z (k + 2) := by rwa [cumSq_top]
      have h_ind : ∀ n : ℕ, 1 ≤ n → x ≤ cumSq z n →
          ∃ m : ℕ, m < n ∧ cumSq z m < x ∧ x ≤ cumSq z (m + 1) := by
        intro n hn hle; induction n with
        | zero => omega
        | succ n ih =>
          by_cases hprev : x ≤ cumSq z n
          · by_cases hn1 : 1 ≤ n
            · obtain ⟨m, hm, h1, h2⟩ := ih hn1 hprev; exact ⟨m, by omega, h1, h2⟩
            · obtain rfl : n = 0 := by omega
              linarith [cumSq_zero z]
          · push Not at hprev; exact ⟨n, Nat.lt_succ_self n, hprev, hle⟩
      obtain ⟨m, hm, h1, h2⟩ := h_ind (k + 2) (by omega) hle_top
      have hm0 : m ≠ 0 := by rintro rfl; linarith
      exact ⟨⟨m, hm⟩, by simp [hobbyRiceInterval, hm0, h1, h2]⟩

private noncomputable def hobbyRicePiece {k : ℕ} (E : Set ℝ) (z : AntipodalSphere (k + 2))
    (j : Fin (k + 2)) : Set ℝ :=
  E ∩ (cumMeasure E) ⁻¹' (hobbyRiceInterval z j)

private lemma measurableSet_hobbyRicePiece {k : ℕ} {E : Set ℝ} (hE_meas : MeasurableSet E)
    (z : AntipodalSphere (k + 2)) (j : Fin (k + 2)) :
    MeasurableSet (hobbyRicePiece E z j) :=
  hE_meas.inter ((continuous_cumMeasure hE_meas).measurable (measurableSet_hobbyRiceInterval z j))

private lemma hobbyRicePiece_pairwiseDisjoint {k : ℕ} (E : Set ℝ)
    (z : AntipodalSphere (k + 2)) : Pairwise (Disjoint on hobbyRicePiece E z) := fun _ _ hij ↦
  ((hobbyRiceInterval_pairwiseDisjoint z hij).preimage (cumMeasure E)).mono
    inter_subset_right inter_subset_right

private lemma iUnion_hobbyRicePiece {k : ℕ} {E : Set ℝ}
    (hE_pos : 0 < (unitIntervalMeasure E).toReal) (z : AntipodalSphere (k + 2)) :
    (⋃ j : Fin (k + 2), hobbyRicePiece E z j) = E := by
  dsimp [hobbyRicePiece]; rw [← inter_iUnion, ← preimage_iUnion, iUnion_hobbyRiceInterval]
  exact inter_eq_left.mpr fun t _ ↦ ⟨cumMeasure_nonneg E t, cumMeasure_le_one hE_pos t⟩

private lemma unitIntervalMeasure_hobbyRicePiece {k : ℕ} {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ unitInterval) (hE_pos : 0 < (unitIntervalMeasure E).toReal)
    (z : AntipodalSphere (k + 2)) (j : Fin (k + 2)) :
    unitIntervalMeasure (hobbyRicePiece E z j) =
      ENNReal.ofReal ((z.1 j) ^ 2 * (unitIntervalMeasure E).toReal) := by
  dsimp [hobbyRicePiece, hobbyRiceInterval]
  split_ifs with hj0
  · rw [measure_inter_preimage_Icc_zero hE_meas hE_sub hE_pos (cumSq_nonneg z 1)
      (cumSq_le_one z (by omega))]
    have hsq : cumSq z 1 = (z.1 j) ^ 2 := by
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]; have h0 := cumSq_succ z ⟨0, by omega⟩; simpa [cumSq_zero] using h0
    rw [hsq]
  · rw [measure_inter_preimage_Ioc hE_meas hE_sub hE_pos (cumSq_nonneg z j.1)
      (cumSq_mono z (Nat.le_succ j.1)) (cumSq_le_one z (by omega)), cumSq_succ,
      add_sub_cancel_left]

private noncomputable def hobbyRiceSignSet {k : ℕ} (E : Set ℝ)
    (z : AntipodalSphere (k + 2)) (p : ℝ → Prop) [DecidablePred p] : Set ℝ :=
  ⋃ j ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ p (z.1 j)), hobbyRicePiece E z j

private lemma measurableSet_hobbyRiceSignSet {k : ℕ} {E : Set ℝ} (hE_meas : MeasurableSet E)
    (z : AntipodalSphere (k + 2)) (p : ℝ → Prop) [DecidablePred p] :
    MeasurableSet (hobbyRiceSignSet E z p) :=
  Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_hobbyRicePiece hE_meas z j

private lemma disjoint_hobbyRiceSignSet {k : ℕ} (E : Set ℝ) (z : AntipodalSphere (k + 2))
    {p q : ℝ → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ x, ¬(p x ∧ q x)) :
    Disjoint (hobbyRiceSignSet E z p) (hobbyRiceSignSet E z q) := by
  rw [hobbyRiceSignSet, hobbyRiceSignSet, disjoint_iUnion_left]; intro i
  rw [disjoint_iUnion_left]; intro hi; rw [disjoint_iUnion_right]; intro j
  rw [disjoint_iUnion_right]; intro hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact hobbyRicePiece_pairwiseDisjoint E z fun h ↦ hpq (z.1 i) ⟨hi, h ▸ hj⟩

private lemma unitIntervalMeasure_hobbyRiceZeroSet {k : ℕ} {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ unitInterval) (hE_pos : 0 < (unitIntervalMeasure E).toReal)
    (z : AntipodalSphere (k + 2)) [DecidablePred (fun x : ℝ ↦ x = 0)] :
    unitIntervalMeasure (hobbyRiceSignSet E z (· = 0)) = 0 := by
  rw [hobbyRiceSignSet, measure_biUnion_finset
    (fun i _ j _ hij ↦ hobbyRicePiece_pairwiseDisjoint E z hij)
    (fun j _ ↦ measurableSet_hobbyRicePiece hE_meas z j)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [unitIntervalMeasure_hobbyRicePiece hE_meas hE_sub hE_pos z j, hj]; simp

private lemma hobbyRiceSignSet_smul_gen {k : ℕ} (E : Set ℝ) (z : AntipodalSphere (k + 2))
    (p : ℝ → Prop) [DecidablePred p] [DecidablePred fun x ↦ p (-x)] :
    hobbyRiceSignSet E (Multiplicative.ofAdd (1 : ZMod 2) • z) p =
      hobbyRiceSignSet E z (fun x ↦ p (-x)) := by
  ext t; simp only [hobbyRiceSignSet, hobbyRicePiece, hobbyRiceInterval, mem_iUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, AntipodalSphere.val_smul_apply, zmod2Sign_gen,
    neg_mul, one_mul, cumSq_neg_gen]

private lemma continuous_setIntegral_hobbyRicePosSet {k : ℕ} {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ unitInterval)
    (hE_pos : 0 < (unitIntervalMeasure E).toReal)
    {g : ℝ → ℝ} (hg : Integrable g unitIntervalMeasure) :
    Continuous (fun z : AntipodalSphere (k + 2) ↦
      ∫ t in hobbyRiceSignSet E z (0 < ·), g t ∂unitIntervalMeasure) := by
  classical
  have hsum : ∀ z : AntipodalSphere (k + 2),
      (∫ t in hobbyRiceSignSet E z (0 < ·), g t ∂unitIntervalMeasure) =
        ∑ j : Fin (k + 2), if 0 < z.1 j then
          ∫ t in hobbyRicePiece E z j, g t ∂unitIntervalMeasure else 0 := fun z ↦ by
    rw [hobbyRiceSignSet, integral_biUnion_finset _
      (fun j _ ↦ measurableSet_hobbyRicePiece hE_meas z j)
      (fun i _ j _ hij ↦ hobbyRicePiece_pairwiseDisjoint E z hij) (fun _ _ ↦ hg.integrableOn),
      ← Finset.sum_filter]
  simp_rw [hsum]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  rw [continuous_iff_continuousAt]; intro z₀
  have hhcoord : Continuous (fun z : AntipodalSphere (k + 2) ↦ (z.1.ofLp j : ℝ)) :=
    ((continuous_apply j).comp
      (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin (k + 2) ↦ ℝ))).comp
      continuous_subtype_val
  rcases lt_trichotomy (z₀.1 j) 0 with hneg | hzero | hpos
  · have hev : ∀ᶠ z in 𝓝 z₀,
        (if 0 < z.1 j then ∫ t in hobbyRicePiece E z j, g t ∂unitIntervalMeasure else 0) = 0 :=
      (hhcoord.continuousAt.eventually (Iio_mem_nhds hneg)).mono fun z hz ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz.le)
    rw [ContinuousAt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · rw [ContinuousAt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hzero.le)]
    have hlim_piece : Tendsto (fun z : AntipodalSphere (k + 2) ↦
        ∫ t in hobbyRicePiece E z j, g t ∂unitIntervalMeasure) (𝓝 z₀) (𝓝 0) := by
      refine tendsto_setIntegral_of_tendsto_measure_zero hg
        (fun z ↦ measurableSet_hobbyRicePiece hE_meas z j) ?_
      simp_rw [unitIntervalMeasure_hobbyRicePiece hE_meas hE_sub hE_pos]
      have h0 : (z₀.1 j) ^ 2 * (unitIntervalMeasure E).toReal = 0 := by simp [hzero]
      have hsq_lim : Tendsto (fun z : AntipodalSphere (k + 2) ↦
          (z.1 j) ^ 2 * (unitIntervalMeasure E).toReal) (𝓝 z₀) (𝓝 0) := by
        rw [← h0]; exact ((hhcoord.pow 2).mul_const _).continuousAt
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsq_lim
    rw [Metric.tendsto_nhds] at hlim_piece ⊢
    intro ε hε; refine (hlim_piece ε hε).mono fun z hz ↦ ?_
    split_ifs
    · exact hz
    · simpa using hε
  · have hev : ∀ᶠ z in 𝓝 z₀,
        (if 0 < z.1 j then ∫ t in hobbyRicePiece E z j, g t ∂unitIntervalMeasure else 0) =
          ∫ t in hobbyRicePiece E z j, g t ∂unitIntervalMeasure :=
      (hhcoord.continuousAt.eventually (Ioi_mem_nhds hpos)).mono fun z hz ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hz h
    rw [ContinuousAt, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    let a : AntipodalSphere (k + 2) → ℝ := fun z ↦ cumSq z j.1
    let b : AntipodalSphere (k + 2) → ℝ := fun z ↦ cumSq z (j.1 + 1)
    let symmDiffSet : AntipodalSphere (k + 2) → Set ℝ := fun z ↦
      (hobbyRicePiece E z j \ hobbyRicePiece E z₀ j) ∪
        (hobbyRicePiece E z₀ j \ hobbyRicePiece E z j)
    have hdiff_eq : ∀ z : AntipodalSphere (k + 2),
        (∫ t in hobbyRicePiece E z j, g t ∂unitIntervalMeasure) -
          (∫ t in hobbyRicePiece E z₀ j, g t ∂unitIntervalMeasure) =
        (∫ t in hobbyRicePiece E z j \ hobbyRicePiece E z₀ j, g t ∂unitIntervalMeasure) -
          (∫ t in hobbyRicePiece E z₀ j \ hobbyRicePiece E z j, g t ∂unitIntervalMeasure) := by
      intro z
      have h1' := setIntegral_union (s := hobbyRicePiece E z j \ hobbyRicePiece E z₀ j)
        (t := hobbyRicePiece E z j ∩ hobbyRicePiece E z₀ j)
        (disjoint_sdiff_self_left.mono_right inter_subset_right)
        ((measurableSet_hobbyRicePiece hE_meas z j).inter
          (measurableSet_hobbyRicePiece hE_meas z₀ j))
        hg.integrableOn hg.integrableOn
      have h2' := setIntegral_union (s := hobbyRicePiece E z₀ j \ hobbyRicePiece E z j)
        (t := hobbyRicePiece E z₀ j ∩ hobbyRicePiece E z j)
        (disjoint_sdiff_self_left.mono_right inter_subset_right)
        ((measurableSet_hobbyRicePiece hE_meas z₀ j).inter
          (measurableSet_hobbyRicePiece hE_meas z j))
        hg.integrableOn hg.integrableOn
      rw [sdiff_union_inter] at h1' h2'
      rw [h1', h2', inter_comm (hobbyRicePiece E z₀ j)]; ring
    have hmeas_symm : Tendsto (fun z : AntipodalSphere (k + 2) ↦
        unitIntervalMeasure (symmDiffSet z)) (𝓝 z₀) (𝓝 0) := by
      have hdiff_sub : ∀ z₁ z₂ : AntipodalSphere (k + 2),
          hobbyRicePiece E z₁ j \ hobbyRicePiece E z₂ j ⊆
            (E ∩ (cumMeasure E) ⁻¹' Ioc (min (a z₁) (a z₂)) (max (a z₁) (a z₂))) ∪
              (E ∩ (cumMeasure E) ⁻¹' Ioc (min (b z₁) (b z₂)) (max (b z₁) (b z₂))) := by
        intro z₁ z₂ t ⟨ht₁, hnt₂⟩
        have hmem_piece : ∀ w : AntipodalSphere (k + 2),
            t ∈ hobbyRicePiece E w j → t ∈ E ∧ a w ≤ cumMeasure E t ∧ cumMeasure E t ≤ b w := by
          intro w hw; refine ⟨hw.1, ?_⟩
          have hwi := hw.2; dsimp [hobbyRiceInterval] at hwi
          split_ifs at hwi with hj0
          · dsimp [a, b]; rw [hj0, cumSq_zero]; exact ⟨hwi.1, hwi.2⟩
          · exact ⟨hwi.1.le, hwi.2⟩
        obtain ⟨htE, ha₁, hb₁⟩ := hmem_piece z₁ ht₁
        have hnot_i : ¬ (cumMeasure E t ∈ hobbyRiceInterval z₂ j) := fun hi ↦ hnt₂ ⟨htE, hi⟩
        dsimp [hobbyRiceInterval] at hnot_i
        split_ifs at hnot_i with hj0
        · dsimp [a, b] at ha₁ hb₁ ⊢; rw [hj0] at ha₁ hb₁ ⊢; rw [cumSq_zero] at ha₁
          rw [mem_Icc, not_and_or] at hnot_i
          rcases hnot_i with hlt0 | hgtb
          · exfalso; linarith
          · push Not at hgtb
            exact Or.inr ⟨htE, lt_of_le_of_lt (min_le_right _ _) hgtb, le_max_of_le_left hb₁⟩
        · have hwi₁ := ht₁.2; dsimp [hobbyRiceInterval] at hwi₁
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0] at hwi₁
          rw [mem_Ioc, not_and_or] at hnot_i
          rcases hnot_i with hlea | hgtb
          · push Not at hlea
            exact Or.inl ⟨htE, lt_of_le_of_lt (min_le_left _ _) hwi₁.1,
              le_max_of_le_right hlea⟩
          · push Not at hgtb
            exact Or.inr ⟨htE, lt_of_le_of_lt (min_le_right _ _) hgtb, le_max_of_le_left hb₁⟩
      have hbound : ∀ z : AntipodalSphere (k + 2),
          unitIntervalMeasure (symmDiffSet z) ≤
            ENNReal.ofReal ((|a z - a z₀| + |b z - b z₀|) * (unitIntervalMeasure E).toReal) := by
        intro z
        let loA := min (a z) (a z₀); let hiA := max (a z) (a z₀)
        let loB := min (b z) (b z₀); let hiB := max (b z) (b z₀)
        have hsub_sdiff : symmDiffSet z ⊆
            (E ∩ (cumMeasure E) ⁻¹' Ioc loA hiA) ∪ (E ∩ (cumMeasure E) ⁻¹' Ioc loB hiB) := by
          refine union_subset (hdiff_sub z z₀) ?_
          have h2 := hdiff_sub z₀ z
          rwa [min_comm (a z₀) (a z), max_comm (a z₀) (a z),
            min_comm (b z₀) (b z), max_comm (b z₀) (b z)] at h2
        have hmA := measure_inter_preimage_Ioc hE_meas hE_sub hE_pos (a := loA) (b := hiA)
          (le_min (cumSq_nonneg z j.1) (cumSq_nonneg z₀ j.1)) min_le_max
          (max_le (cumSq_le_one z (by omega)) (cumSq_le_one z₀ (by omega)))
        have hmB := measure_inter_preimage_Ioc hE_meas hE_sub hE_pos (a := loB) (b := hiB)
          (le_min (cumSq_nonneg z (j.1 + 1)) (cumSq_nonneg z₀ (j.1 + 1))) min_le_max
          (max_le (cumSq_le_one z (by omega)) (cumSq_le_one z₀ (by omega)))
        calc unitIntervalMeasure (symmDiffSet z)
            ≤ unitIntervalMeasure
                ((E ∩ (cumMeasure E) ⁻¹' Ioc loA hiA) ∪ (E ∩ (cumMeasure E) ⁻¹' Ioc loB hiB)) :=
              measure_mono hsub_sdiff
          _ ≤ unitIntervalMeasure (E ∩ (cumMeasure E) ⁻¹' Ioc loA hiA) +
                unitIntervalMeasure (E ∩ (cumMeasure E) ⁻¹' Ioc loB hiB) := measure_union_le _ _
          _ = ENNReal.ofReal ((|a z - a z₀| + |b z - b z₀|) * (unitIntervalMeasure E).toReal) := by
              rw [hmA, hmB, max_sub_min_eq_abs, max_sub_min_eq_abs,
                abs_sub_comm (a z₀) (a z), abs_sub_comm (b z₀) (b z),
                ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
                  (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg), add_mul]
      have hlim_rhs : Tendsto (fun z : AntipodalSphere (k + 2) ↦
          ENNReal.ofReal ((|a z - a z₀| + |b z - b z₀|) * (unitIntervalMeasure E).toReal))
          (𝓝 z₀) (𝓝 0) := by
        have h0 : (|a z₀ - a z₀| + |b z₀ - b z₀|) * (unitIntervalMeasure E).toReal = 0 := by simp
        have hcont_rhs : Continuous (fun z : AntipodalSphere (k + 2) ↦
            (|a z - a z₀| + |b z - b z₀|) * (unitIntervalMeasure E).toReal) :=
          (((continuous_cumSq j.1).sub continuous_const).abs.add
            ((continuous_cumSq (j.1 + 1)).sub continuous_const).abs).mul_const _
        have hat : ContinuousAt (fun z : AntipodalSphere (k + 2) ↦
            (|a z - a z₀| + |b z - b z₀|) * (unitIntervalMeasure E).toReal) z₀ :=
          hcont_rhs.continuousAt
        rw [ContinuousAt, h0] at hat
        have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hat
        rwa [ENNReal.ofReal_zero] at hcomp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun _ ↦ zero_le) hbound
    have hlim_d : ∀ {S₁ S₂ : AntipodalSphere (k + 2) → Set ℝ},
        (∀ z, MeasurableSet (S₁ z)) → (∀ z, MeasurableSet (S₂ z)) →
        (∀ z, S₁ z \ S₂ z ⊆ symmDiffSet z) →
        Tendsto (fun z ↦ ∫ t in S₁ z \ S₂ z, g t ∂unitIntervalMeasure) (𝓝 z₀) (𝓝 0) :=
      fun hS₁ hS₂ hsub ↦ tendsto_setIntegral_of_tendsto_measure_zero hg
        (fun z ↦ (hS₁ z).diff (hS₂ z))
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmeas_symm
          (fun _ ↦ zero_le) (fun z ↦ measure_mono (hsub z)))
    have hlim_d1 := hlim_d (fun z ↦ measurableSet_hobbyRicePiece hE_meas z j)
      (fun _ ↦ measurableSet_hobbyRicePiece hE_meas z₀ j) (fun _ ↦ subset_union_left)
    have hlim_d2 := hlim_d (fun _ ↦ measurableSet_hobbyRicePiece hE_meas z₀ j)
      (fun z ↦ measurableSet_hobbyRicePiece hE_meas z j) (fun _ ↦ subset_union_right)
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [hdiff_eq]
    simpa using (hlim_d1.sub hlim_d2).norm

/-- **Hobby–Rice equal-measure bisection on measurable subsets of `[0, 1]`**:
for any `k : ℕ`, any `k` integrable functions `ψ : Fin k → ℝ → ℝ` with respect to
`unitIntervalMeasure`, and any measurable subset `E ⊆ unitInterval`, there exists a measurable
partition `E = E₀ ⊔ E₁` into disjoint measurable sets of equal measure
`(1 / 2) * unitIntervalMeasure E` having identical integrals against every `ψ r`. -/
theorem hobbyRice_bisection {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ : ∀ r : Fin k, Integrable (ψ r) unitIntervalMeasure)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ unitInterval) :
    ∃ E₀ E₁ : Set ℝ,
      MeasurableSet E₀ ∧ MeasurableSet E₁ ∧ E₀ ⊆ E ∧ E₁ ⊆ E ∧
      Disjoint E₀ E₁ ∧ E₀ ∪ E₁ = E ∧
      unitIntervalMeasure E₀ = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure E ∧
      unitIntervalMeasure E₁ = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure E ∧
      ∀ r : Fin k, ∫ t in E₀, ψ r t ∂unitIntervalMeasure =
        ∫ t in E₁, ψ r t ∂unitIntervalMeasure := by
  classical
  by_cases hE_zero : unitIntervalMeasure E = 0
  · refine ⟨E, ∅, hE_meas, MeasurableSet.empty, Subset.rfl, empty_subset E,
      disjoint_empty E, union_empty E, by simp [hE_zero], by simp [hE_zero], fun r ↦ ?_⟩
    rw [setIntegral_measure_zero _ hE_zero, setIntegral_empty]
  · have hE_pos : 0 < (unitIntervalMeasure E).toReal :=
      ENNReal.toReal_pos hE_zero (measure_ne_top unitIntervalMeasure E)
    let coordFn (g : ℝ → ℝ) : AntipodalSphere (k + 2) → ℝ := fun z ↦
      (∫ t in hobbyRiceSignSet E z (0 < ·), g t ∂unitIntervalMeasure) -
        (∫ t in hobbyRiceSignSet E z (· < 0), g t ∂unitIntervalMeasure)
    have hcoord_cont : ∀ {g : ℝ → ℝ},
        Integrable g unitIntervalMeasure → Continuous (coordFn g) := fun {g} hg ↦ by
      have hpos_c := @continuous_setIntegral_hobbyRicePosSet k E hE_meas hE_sub hE_pos g hg
      have hneg_eq : (fun z : AntipodalSphere (k + 2) ↦
          ∫ t in hobbyRiceSignSet E z (· < 0), g t ∂unitIntervalMeasure) =
          (fun z : AntipodalSphere (k + 2) ↦
            ∫ t in hobbyRiceSignSet E z (0 < ·), g t ∂unitIntervalMeasure) ∘
            fun z : AntipodalSphere (k + 2) ↦ Multiplicative.ofAdd (1 : ZMod 2) • z := by
        ext z; simp [hobbyRiceSignSet_smul_gen]
      exact hpos_c.sub (hneg_eq ▸ hpos_c.comp (continuous_const_smul _))
    let Φ : AntipodalSphere (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) := fun z ↦
      WithLp.toLp 2 fun c : Fin (k + 1) ↦
        if hc : c.1 < k then coordFn (ψ ⟨c.1, hc⟩) z else coordFn (fun _ ↦ 1) z
    have hΦ_cont : Continuous Φ :=
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (k + 1) ↦ ℝ)).comp
        (continuous_pi_iff.mpr fun c ↦ by
          dsimp only; split_ifs with hc
          exacts [hcoord_cont (hψ ⟨c.1, hc⟩), hcoord_cont (integrable_const (1 : ℝ))])
    have hΦ_odd : ∀ z : AntipodalSphere (k + 2),
        Φ (Multiplicative.ofAdd (1 : ZMod 2) • z) = -Φ z := fun z ↦ by
      ext c
      change (if hc : c.1 < k then
          coordFn (ψ ⟨c.1, hc⟩) (Multiplicative.ofAdd (1 : ZMod 2) • z)
        else coordFn (fun _ ↦ 1) (Multiplicative.ofAdd (1 : ZMod 2) • z)) =
        -(if hc : c.1 < k then coordFn (ψ ⟨c.1, hc⟩) z else coordFn (fun _ ↦ 1) z)
      simp only [coordFn, hobbyRiceSignSet_smul_gen, Left.neg_pos_iff, neg_lt_zero]
      split_ifs <;> ring
    have hex_zero : ∃ z : AntipodalSphere (k + 2), Φ z = 0 := by
      by_contra hno; push Not at hno
      let f_sphere : AntipodalSphere (k + 2) → AntipodalSphere (k + 1) := fun z ↦
        ⟨‖Φ z‖⁻¹ • Φ z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hno z))),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hno z))]⟩
      have hf_cont : Continuous f_sphere := Continuous.subtype_mk
        ((hΦ_cont.norm.inv₀ fun z ↦ norm_ne_zero_iff.mpr (hno z)).smul hΦ_cont) _
      have hf_anti : ∀ g : Multiplicative (ZMod 2), ∀ z : AntipodalSphere (k + 2),
          f_sphere (g • z) = g • f_sphere z := fun g z ↦ by
        rcases zmod2MulEquivIntUnits.symm.surjective g with ⟨u, rfl⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · ext c; have hval : (Multiplicative.ofAdd (1 : ZMod 2) • f_sphere z).1 c =
              -(‖Φ z‖⁻¹ * (Φ z).ofLp c) := by
            rw [AntipodalSphere.val_smul_apply, zmod2Sign_gen]; simp [f_sphere]
          dsimp only [f_sphere, zmod2MulEquivIntUnits_symm_neg_one]
          rw [hΦ_odd, norm_neg, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, mul_neg]
          exact hval.symm
      exact (AntipodalSphere.borsukUlamFor_iff (k + 1)).mp
        (AntipodalSphere.borsukUlamFor (k + 1)) |>.false
        { toFun := f_sphere, continuous_toFun := hf_cont, map_smul' := hf_anti }
    obtain ⟨z, hz⟩ := hex_zero
    let E₀ : Set ℝ := hobbyRiceSignSet E z (0 < ·) ∪ hobbyRiceSignSet E z (· = 0)
    let E₁ : Set ℝ := hobbyRiceSignSet E z (· < 0)
    have hdisj_pn := disjoint_hobbyRiceSignSet E z fun x ⟨(h1 : 0 < x), (h2 : x < 0)⟩ ↦ by linarith
    have hdisj_pz := disjoint_hobbyRiceSignSet E z fun x ⟨(h1 : 0 < x), (h2 : x = 0)⟩ ↦ by linarith
    have hdisj_zn := disjoint_hobbyRiceSignSet E z fun x ⟨(h1 : x = 0), (h2 : x < 0)⟩ ↦ by linarith
    have hunion_E : E₀ ∪ E₁ = E := by
      rw [← iUnion_hobbyRicePiece hE_pos z]; ext t
      simp only [E₀, E₁, hobbyRiceSignSet, mem_union, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨j, htj⟩ ↦ ?_⟩
      · rintro ((⟨j, _, htj⟩ | ⟨j, _, htj⟩) | ⟨j, _, htj⟩) <;> exact ⟨j, htj⟩
      · rcases lt_trichotomy (z.1 j) 0 with h1 | h2 | h3
        exacts [Or.inr ⟨j, h1, htj⟩, Or.inl (Or.inr ⟨j, h2, htj⟩), Or.inl (Or.inl ⟨j, h3, htj⟩)]
    have hm_zero : unitIntervalMeasure (hobbyRiceSignSet E z (· = 0)) = 0 :=
      unitIntervalMeasure_hobbyRiceZeroSet hE_meas hE_sub hE_pos z
    have hmeas_eq : unitIntervalMeasure E₀ = unitIntervalMeasure E₁ := by
      have hk_coord := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦
        v.ofLp ⟨k, Nat.lt_succ_self k⟩) hz
      change (if hc : k < k then coordFn (ψ ⟨k, hc⟩) z else coordFn (fun _ ↦ 1) z) = 0 at hk_coord
      rw [dite_eq_right_iff.mpr fun hc ↦ False.elim (lt_irrefl k hc)] at hk_coord
      simp only [coordFn, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        sub_eq_zero] at hk_coord
      have heq_pn : unitIntervalMeasure (hobbyRiceSignSet E z (0 < ·)) =
          unitIntervalMeasure (hobbyRiceSignSet E z (· < 0)) :=
        (ENNReal.toReal_eq_toReal_iff' (measure_ne_top unitIntervalMeasure _)
          (measure_ne_top unitIntervalMeasure _)).mp hk_coord
      dsimp [E₀, E₁]; rw [measure_union hdisj_pz (measurableSet_hobbyRiceSignSet hE_meas z _),
        hm_zero, add_zero, heq_pn]
    have hmeas_half : unitIntervalMeasure E₀ = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure E := by
      have htot : unitIntervalMeasure E = unitIntervalMeasure E₀ + unitIntervalMeasure E₁ := by
        rw [← hunion_E, measure_union (hdisj_pn.union_left hdisj_zn)
          (measurableSet_hobbyRiceSignSet hE_meas z _)]
      rw [← hmeas_eq, ← two_mul] at htot
      rw [htot, one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    refine ⟨E₀, E₁, (measurableSet_hobbyRiceSignSet hE_meas z _).union
        (measurableSet_hobbyRiceSignSet hE_meas z _), measurableSet_hobbyRiceSignSet hE_meas z _,
      by rw [← hunion_E]; exact subset_union_left, by rw [← hunion_E]; exact subset_union_right,
      hdisj_pn.union_left hdisj_zn, hunion_E, hmeas_half, hmeas_eq ▸ hmeas_half, fun r ↦ ?_⟩
    have hr_coord := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦
      v.ofLp ⟨r.1, Nat.lt_succ_of_lt r.2⟩) hz
    change (if hc : r.1 < k then coordFn (ψ ⟨r.1, hc⟩) z else coordFn (fun _ ↦ 1) z) = 0 at hr_coord
    split_ifs at hr_coord with hrc
    · simp only [coordFn, sub_eq_zero] at hr_coord
      dsimp [E₀, E₁]; rw [setIntegral_union hdisj_pz (measurableSet_hobbyRiceSignSet hE_meas z _)
        (hψ r).integrableOn (hψ r).integrableOn, setIntegral_measure_zero _ hm_zero, add_zero,
        hr_coord]
    · exact False.elim (hrc r.2)

end HobbyRice

end Papers.arxiv_2108_03057
