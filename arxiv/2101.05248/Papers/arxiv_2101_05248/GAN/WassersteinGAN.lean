module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Wasserstein GAN Operator-Space Min-Max Analysis (Appendix D.1.3)

Complete formalization of the Wasserstein GAN (WGAN) zero-sum operator-space
game over a finite metric space `𝒩` (`appendix/gan_connections.tex`,
Section D.1.3):

* **Carriers & Earth Mover's Distance**:
  `wganSimplex`, `wganPayoff`, `wganLipDisc`, `wganSimplexPMF`,
  `wganSimplexMeasure`, `wganEMD`, `wganWassersteinEDist_ne_top`, and
  `wganEMD_eq_sInf_couplingCost`.
* **Optimal Discriminator via Kantorovich–Rubinstein Duality**:
  `lemma_wgan_opt_d`, `wgan_sSup_payoff_eq_wganEMD`, and `wganEMD_eq_zero_iff`.
* **Optimal Generator against Fixed Discriminator**:
  `wganMaxDiscSet`, `lemma_wgan_opt_g`, and `wgan_sInf_payoff_eq`.
* **Min-Max Generator & Realizable Uniqueness**:
  `lemma_wgan_opt_maxmin`, `wgan_exists_opt_maxmin`, and
  `wgan_opt_maxmin_realizable`.
* **Max-Min Constant Discriminator Characterization**:
  `wgan_opt_minmax_const`, `wgan_opt_minmax_iff_const`,
  `lemma_wgan_opt_minmax`, and `wgan_saddlePoint_realizable`.
* **Non-Vacuity Verification on `Fin 2`**:
  `wganFin2Data`, `wganFin2Gen`, and `wgan_fin2_sanity`.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`appendix/gan_connections.tex`, lines 322–419):

* WGAN game setup and Earth Mover's Distance (lines 322–353):
  `wganSimplex`, `wganPayoff`, `wganLipDisc`, `wganSimplexPMF`,
  `wganSimplexMeasure`, `wganEMD`, `wganEMD_eq_sInf_couplingCost`.
* Lemma 14 (lines 334–353): `lemma_wgan_opt_d`.
* Lemma 15 (lines 357–378): `wganMaxDiscSet`,
  `lemma_wgan_opt_g`, `wgan_sInf_payoff_eq`.
* Lemma 16 (lines 380–392): `lemma_wgan_opt_maxmin`,
  `wgan_exists_opt_maxmin`, `wgan_opt_maxmin_realizable`.
* Lemma 17 (lines 395–418): `wgan_opt_minmax_const`,
  `wgan_opt_minmax_iff_const`, `lemma_wgan_opt_minmax`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2101_05248

/-! ### 1. WGAN Simplex, Payoff, `1`-Lipschitz Discriminators, and Simplex Laws -/

section Carriers

variable {𝒩 : Type*}

/-- Standard probability simplex on `𝒩`, realized canonically as the weight image of
`Convexity.StdSimplex ℝ 𝒩`. -/
abbrev wganSimplex (𝒩 : Type*) : Set (𝒩 → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ 𝒩 ↦ ⇑t.weights

/-- Defining equality for `wganSimplex`. -/
theorem wganSimplex_def (𝒩 : Type*) :
    wganSimplex 𝒩 = Set.range (fun t : Convexity.StdSimplex ℝ 𝒩 ↦ ⇑t.weights) :=
  rfl

@[grind =]
theorem mem_wganSimplex_iff [Fintype 𝒩] {p : 𝒩 → ℝ} :
    p ∈ wganSimplex 𝒩 ↔ (∀ x : 𝒩, 0 ≤ p x) ∧ ∑ x : 𝒩, p x = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- `wganSimplex 𝒩` is convex over `ℝ`. -/
theorem wgan_convex_simplex (𝒩 : Type*) : Convex ℝ (wganSimplex 𝒩) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ 𝒩

/-- `wganSimplex 𝒩` is compact on any finite type `𝒩`. -/
theorem wgan_isCompact_simplex [Finite 𝒩] : IsCompact (wganSimplex 𝒩) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ 𝒩).continuous

/-- Every Dirac basis vector `Pi.single x 1` belongs to `wganSimplex 𝒩`. -/
theorem wgan_single_mem_simplex [Finite 𝒩] [DecidableEq 𝒩] (x : 𝒩) :
    Pi.single x (1 : ℝ) ∈ wganSimplex 𝒩 := by
  let _ := Fintype.ofFinite 𝒩
  rw [mem_wganSimplex_iff]
  refine ⟨fun y ↦ ?_, by simp⟩
  by_cases hxy : y = x <;> simp [hxy]

/-- Zero-sum WGAN operator-space payoff `V(G, D) = ∑ x, (pData x - pG x) * D x`. -/
def wganPayoff [Fintype 𝒩] (pData pG D : 𝒩 → ℝ) : ℝ :=
  ∑ x : 𝒩, (pData x - pG x) * D x

/-- Defining equality for `wganPayoff`. -/
theorem wganPayoff_def [Fintype 𝒩] (pData pG D : 𝒩 → ℝ) :
    wganPayoff pData pG D = ∑ x : 𝒩, (pData x - pG x) * D x := by
  unfold wganPayoff; rfl

@[simp, grind =]
theorem wganPayoff_apply [Fintype 𝒩] (pData pG D : 𝒩 → ℝ) :
    wganPayoff pData pG D = ∑ x : 𝒩, (pData x - pG x) * D x := by
  unfold wganPayoff; rfl

/-- Difference-of-expectations expansion `V(G, D) = ∑ pData * D - ∑ pG * D`. -/
theorem wganPayoff_eq_sub_sum [Fintype 𝒩] (pData pG D : 𝒩 → ℝ) :
    wganPayoff pData pG D = (∑ x : 𝒩, pData x * D x) - ∑ x : 𝒩, pG x * D x := by
  simp only [wganPayoff_apply, sub_mul, Finset.sum_sub_distrib]

@[grind =]
theorem wganPayoff_self [Fintype 𝒩] (p D : 𝒩 → ℝ) :
    wganPayoff p p D = 0 := by
  simp [wganPayoff_apply]

/-- Shifting `D` by an additive constant leaves `wganPayoff` invariant on `wganSimplex 𝒩`. -/
theorem wganPayoff_add_const [Fintype 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩)
    (D : 𝒩 → ℝ) (c : ℝ) :
    wganPayoff pData pG (fun x ↦ D x + c) = wganPayoff pData pG D := by
  obtain ⟨-, hsumData⟩ := mem_wganSimplex_iff.mp hpData
  obtain ⟨-, hsumG⟩ := mem_wganSimplex_iff.mp hpG
  simp only [wganPayoff_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, hsumData, hsumG, sub_self, zero_mul, add_zero]

/-- Any constant discriminator yields payoff `0` between simplex distributions. -/
theorem wganPayoff_const [Fintype 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩) (c : ℝ) :
    wganPayoff pData pG (fun _ ↦ c) = 0 := by
  simpa using wganPayoff_add_const hpData hpG (fun _ ↦ 0) c

/-- Set `{D : 𝒩 → ℝ | ∀ x x', |D x - D x'| ≤ dist x x'}` of `1`-Lipschitz discriminators. -/
def wganLipDisc [PseudoMetricSpace 𝒩] : Set (𝒩 → ℝ) :=
  {D | ∀ x x' : 𝒩, |D x - D x'| ≤ dist x x'}

/-- Defining equality for `wganLipDisc`. -/
theorem wganLipDisc_def [PseudoMetricSpace 𝒩] :
    wganLipDisc (𝒩 := 𝒩) = {D | ∀ x x' : 𝒩, |D x - D x'| ≤ dist x x'} := by
  unfold wganLipDisc; rfl

@[simp, grind =]
theorem mem_wganLipDisc_iff [PseudoMetricSpace 𝒩] {D : 𝒩 → ℝ} :
    D ∈ wganLipDisc ↔ ∀ x x' : 𝒩, |D x - D x'| ≤ dist x x' := by
  rw [wganLipDisc_def]; rfl

/-- Membership in `wganLipDisc` is equivalent to `LipschitzWith 1 D`. -/
theorem wgan_mem_lipDisc_iff_lipschitzWith [PseudoMetricSpace 𝒩] {D : 𝒩 → ℝ} :
    D ∈ wganLipDisc ↔ LipschitzWith 1 D := by
  rw [mem_wganLipDisc_iff, lipschitzWith_iff_dist_le_mul]
  simp [Real.dist_eq]

/-- Constant functions are `1`-Lipschitz discriminators. -/
theorem wgan_const_mem_lipDisc [PseudoMetricSpace 𝒩] (c : ℝ) :
    (fun _ : 𝒩 ↦ c) ∈ wganLipDisc := by
  intro x x'
  simp [dist_nonneg]

/-- Shifting a `1`-Lipschitz discriminator by a constant preserves `wganLipDisc`. -/
theorem wgan_sub_const_mem_lipDisc [PseudoMetricSpace 𝒩] {D : 𝒩 → ℝ}
    (hD : D ∈ wganLipDisc) (c : ℝ) :
    (fun x ↦ D x - c) ∈ wganLipDisc := fun x x' ↦ by
  simpa [sub_sub_sub_cancel_right] using hD x x'

private lemma nonempty_of_mem_wganSimplex [Finite 𝒩] {p : 𝒩 → ℝ}
    (hp : p ∈ wganSimplex 𝒩) : Nonempty 𝒩 := by
  let _ := Fintype.ofFinite 𝒩
  obtain ⟨-, hsum⟩ := mem_wganSimplex_iff.mp hp
  by_contra! h
  simp at hsum

private lemma sum_ofReal_eq_one_of_mem_wganSimplex [Fintype 𝒩] {p : 𝒩 → ℝ}
    (hp : p ∈ wganSimplex 𝒩) :
    ∑ x : 𝒩, ENNReal.ofReal (p x) = 1 := by
  obtain ⟨hnn, hsum⟩ := mem_wganSimplex_iff.mp hp
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), hsum, ENNReal.ofReal_one]

/-- Probability mass function on `𝒩` associated with a simplex vector `p ∈ wganSimplex 𝒩`. -/
noncomputable def wganSimplexPMF [Fintype 𝒩] (p : 𝒩 → ℝ)
    (hp : p ∈ wganSimplex 𝒩) : PMF 𝒩 :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) (sum_ofReal_eq_one_of_mem_wganSimplex hp)

@[simp, grind =]
theorem wganSimplexPMF_apply [Fintype 𝒩] (p : 𝒩 → ℝ) (hp : p ∈ wganSimplex 𝒩)
    (x : 𝒩) :
    wganSimplexPMF p hp x = ENNReal.ofReal (p x) := by
  unfold wganSimplexPMF; rfl

@[grind =]
theorem wganSimplexPMF_toReal [Fintype 𝒩] (p : 𝒩 → ℝ) (hp : p ∈ wganSimplex 𝒩)
    (x : 𝒩) :
    (wganSimplexPMF p hp x).toReal = p x := by
  rw [wganSimplexPMF_apply, ENNReal.toReal_ofReal ((mem_wganSimplex_iff.mp hp).1 x)]

/-- Finite weighted Dirac measure `∑ x, ENNReal.ofReal (p x) • Measure.dirac x` on `𝒩`. -/
noncomputable def wganSimplexMeasure [Fintype 𝒩] [MeasurableSpace 𝒩]
    (p : 𝒩 → ℝ) : Measure 𝒩 :=
  ∑ x : 𝒩, ENNReal.ofReal (p x) • Measure.dirac x

/-- Defining equality for `wganSimplexMeasure`. -/
theorem wganSimplexMeasure_def [Fintype 𝒩] [MeasurableSpace 𝒩] (p : 𝒩 → ℝ) :
    wganSimplexMeasure p = ∑ x : 𝒩, ENNReal.ofReal (p x) • Measure.dirac x := by
  unfold wganSimplexMeasure; rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, add_apply, Finset.sum_insert hi, ih]

/-- `wganSimplexMeasure p` coincides with `(wganSimplexPMF p hp).toMeasure` on `wganSimplex 𝒩`. -/
theorem wganSimplexMeasure_eq_toMeasure [Fintype 𝒩] [MeasurableSpace 𝒩]
    {p : 𝒩 → ℝ} (hp : p ∈ wganSimplex 𝒩) :
    wganSimplexMeasure p = (wganSimplexPMF p hp).toMeasure := by
  ext s hs
  rw [wganSimplexMeasure_def, measure_finset_sum_apply, PMF.toMeasure_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x hs]
  by_cases hxs : x ∈ s <;> simp [hxs, wganSimplexPMF_apply]

/-- Earth Mover's Distance (`W₁`) between finite weight vectors `pData` and `pG` via
`TauCeti.wassersteinEDist 1`. -/
noncomputable def wganEMD [Fintype 𝒩] [MetricSpace 𝒩] [MeasurableSpace 𝒩]
    (pData pG : 𝒩 → ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 1 (wganSimplexMeasure pData) (wganSimplexMeasure pG)).toReal

/-- Defining equality for `wganEMD`. -/
theorem wganEMD_def [Fintype 𝒩] [MetricSpace 𝒩] [MeasurableSpace 𝒩]
    (pData pG : 𝒩 → ℝ) :
    wganEMD pData pG =
      (TauCeti.wassersteinEDist 1 (wganSimplexMeasure pData) (wganSimplexMeasure pG)).toReal := by
  unfold wganEMD; rfl

@[simp, grind =]
theorem wganEMD_apply [Fintype 𝒩] [MetricSpace 𝒩] [MeasurableSpace 𝒩]
    (pData pG : 𝒩 → ℝ) :
    wganEMD pData pG =
      (TauCeti.wassersteinEDist 1 (wganSimplexMeasure pData) (wganSimplexMeasure pG)).toReal := by
  unfold wganEMD; rfl

/-- `wganEMD` is always nonnegative. -/
theorem wganEMD_nonneg [Fintype 𝒩] [MetricSpace 𝒩] [MeasurableSpace 𝒩]
    (pData pG : 𝒩 → ℝ) :
    0 ≤ wganEMD pData pG :=
  ENNReal.toReal_nonneg

end Carriers

/-! ### 2. Kantorovich–Rubinstein Duality & Optimal Discriminator (Lemma 14) -/

section OptDiscriminator

variable {𝒩 : Type*}

private lemma lintegral_edist_toPMF_eq [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {μ ν : PMF 𝒩}
    (B : TauCeti.TransportMatrix μ ν) :
    (∫⁻ z : 𝒩 × 𝒩, edist z.1 z.2 ∂B.toPMF.toMeasure) =
      ENNReal.ofReal (B.cost (fun q ↦ dist q.1 q.2)) := by
  rw [lintegral_fintype, B.cost_def,
    ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ mul_nonneg dist_nonneg (B.toRealFun_nonneg z))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton B.toPMF z (measurableSet_singleton z),
    TauCeti.TransportMatrix.toPMF_apply, edist_dist, ENNReal.ofReal_mul dist_nonneg,
    B.toRealFun_apply, ENNReal.ofReal_toReal (B.apply_ne_top z.1 z.2), mul_comm]

private lemma cost_dist_nonneg [Fintype 𝒩] [PseudoMetricSpace 𝒩] {μ ν : PMF 𝒩}
    (B : TauCeti.TransportMatrix μ ν) :
    0 ≤ B.cost (fun q ↦ dist q.1 q.2) := by
  rw [B.cost_def]
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg dist_nonneg (B.toRealFun_nonneg z)

private lemma wassersteinEDist_eq_ofReal_min_cost [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩)
    {A : TauCeti.TransportMatrix (wganSimplexPMF pData hpData) (wganSimplexPMF pG hpG)}
    (hA : ∀ B : TauCeti.TransportMatrix (wganSimplexPMF pData hpData) (wganSimplexPMF pG hpG),
      A.cost (fun q ↦ dist q.1 q.2) ≤ B.cost (fun q ↦ dist q.1 q.2)) :
    TauCeti.wassersteinEDist 1 (wganSimplexMeasure pData) (wganSimplexMeasure pG) =
      ENNReal.ofReal (A.cost (fun q ↦ dist q.1 q.2)) := by
  rw [wganSimplexMeasure_eq_toMeasure hpData, wganSimplexMeasure_eq_toMeasure hpG,
    TauCeti.wassersteinEDist_one_eq_transportCost Measurable.of_discrete]
  refine le_antisymm ?_ ?_
  · rw [← lintegral_edist_toPMF_eq A]
    exact TauCeti.transportCost_le_lintegral A.isCoupling_toPMF_toMeasure _
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    obtain ⟨B, rfl⟩ := hπ.exists_transportMatrix
    rw [lintegral_edist_toPMF_eq B]
    exact ENNReal.ofReal_le_ofReal (hA B)

/-- `TauCeti.wassersteinEDist 1` between simplex distributions on a finite Borel metric space is
finite. -/
theorem wganWassersteinEDist_ne_top [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩) :
    TauCeti.wassersteinEDist 1 (wganSimplexMeasure pData) (wganSimplexMeasure pG) ≠ ⊤ := by
  obtain ⟨A, hA⟩ := TauCeti.TransportMatrix.exists_forall_cost_le
    (fun q : 𝒩 × 𝒩 ↦ dist q.1 q.2) (wganSimplexPMF pData hpData) (wganSimplexPMF pG hpG)
  rw [wassersteinEDist_eq_ofReal_min_cost hpData hpG hA]
  exact ENNReal.ofReal_ne_top

/-- `wganEMD pData pG` equals the minimum coupling cost over `TauCeti.TransportMatrix`. -/
theorem wganEMD_eq_sInf_couplingCost [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩) :
    wganEMD pData pG =
      sInf ((fun A : TauCeti.TransportMatrix (wganSimplexPMF pData hpData)
          (wganSimplexPMF pG hpG) ↦ A.cost (fun q ↦ dist q.1 q.2)) '' Set.univ) := by
  obtain ⟨A, hA⟩ := TauCeti.TransportMatrix.exists_forall_cost_le
    (fun q : 𝒩 × 𝒩 ↦ dist q.1 q.2) (wganSimplexPMF pData hpData) (wganSimplexPMF pG hpG)
  have hW := wassersteinEDist_eq_ofReal_min_cost hpData hpG hA
  have hleast : IsLeast
      ((fun B : TauCeti.TransportMatrix (wganSimplexPMF pData hpData)
          (wganSimplexPMF pG hpG) ↦ B.cost (fun q ↦ dist q.1 q.2)) '' Set.univ)
      (A.cost (fun q ↦ dist q.1 q.2)) :=
    ⟨⟨A, mem_univ A, rfl⟩, by rintro _ ⟨B, -, rfl⟩; exact hA B⟩
  rw [wganEMD_apply, hW, ENNReal.toReal_ofReal (cost_dist_nonneg A), hleast.csInf_eq]

/-- **Lemma 14**: For fixed simplex distributions `pData` and `pG`,
there exists an optimal `1`-Lipschitz discriminator `DStar ∈ wganLipDisc` maximizing
`wganPayoff pData pG` over `wganLipDisc`, and its optimal value equals the supremum over
`wganLipDisc`, the Earth Mover's Distance `wganEMD pData pG`, and the minimum coupling cost. -/
theorem lemma_wgan_opt_d [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩) :
    ∃ DStar ∈ wganLipDisc (𝒩 := 𝒩),
      (∀ D ∈ wganLipDisc, wganPayoff pData pG D ≤ wganPayoff pData pG DStar) ∧
      wganPayoff pData pG DStar = sSup (wganPayoff pData pG '' wganLipDisc) ∧
      wganPayoff pData pG DStar = wganEMD pData pG ∧
      wganPayoff pData pG DStar =
        sInf ((fun A : TauCeti.TransportMatrix (wganSimplexPMF pData hpData)
            (wganSimplexPMF pG hpG) ↦ A.cost (fun q ↦ dist q.1 q.2)) '' Set.univ) := by
  have : Nonempty 𝒩 := nonempty_of_mem_wganSimplex hpData
  set μ := wganSimplexPMF pData hpData
  set ν := wganSimplexPMF pG hpG
  set c : 𝒩 × 𝒩 → ℝ := fun q ↦ dist q.1 q.2
  obtain ⟨A, φ, ψ, hA, hfeas, hduality⟩ := TauCeti.exists_cost_eq_finiteDualValue c μ ν
  let DStar : 𝒩 → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun x' ↦ dist x x' - ψ x')
  have hDStar_lip : DStar ∈ wganLipDisc := by
    have hle : ∀ x x' : 𝒩, DStar x - DStar x' ≤ dist x x' := fun x x' ↦ by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦ ?_
      have hiy : DStar x ≤ dist x y - ψ y :=
        Finset.inf'_le (fun z ↦ dist x z - ψ z) (Finset.mem_univ y)
      linarith [dist_triangle x x' y]
    intro x x'
    rw [abs_sub_le_iff]
    exact ⟨hle x x', by simpa [dist_comm] using hle x' x⟩
  have hφ_le : ∀ x : 𝒩, φ x ≤ DStar x := fun x ↦
    Finset.le_inf' Finset.univ_nonempty _ fun x' _ ↦ by linarith [hfeas x x']
  have hψ_le : ∀ x' : 𝒩, ψ x' ≤ -DStar x' := fun x' ↦ by
    have hxx : DStar x' ≤ dist x' x' - ψ x' :=
      Finset.inf'_le (fun y ↦ dist x' y - ψ y) (Finset.mem_univ x')
    rw [dist_self, zero_sub] at hxx
    linarith
  have hpay_eq_dual : ∀ D : 𝒩 → ℝ,
      wganPayoff pData pG D = TauCeti.finiteDualValue μ ν D (fun x ↦ -D x) := fun D ↦ by
    rw [TauCeti.finiteDualValue_def, wganPayoff_eq_sub_sum]
    simp only [μ, ν, wganSimplexPMF_toReal, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hub : ∀ D ∈ wganLipDisc, wganPayoff pData pG D ≤ A.cost c := fun D hD ↦ by
    rw [hpay_eq_dual]
    refine A.finiteDualValue_le_cost fun x x' ↦ ?_
    have hlip := (abs_sub_le_iff.mp (hD x x')).1
    linarith
  have hlb : A.cost c ≤ wganPayoff pData pG DStar := by
    rw [hduality, hpay_eq_dual]
    exact TauCeti.finiteDualValue_mono hφ_le hψ_le
  have hval : wganPayoff pData pG DStar = A.cost c :=
    le_antisymm (hub DStar hDStar_lip) hlb
  have hopt : ∀ D ∈ wganLipDisc, wganPayoff pData pG D ≤ wganPayoff pData pG DStar :=
    fun D hD ↦ (hub D hD).trans_eq hval.symm
  have hgreat : IsGreatest (wganPayoff pData pG '' wganLipDisc)
      (wganPayoff pData pG DStar) :=
    ⟨⟨DStar, hDStar_lip, rfl⟩, by rintro _ ⟨D, hD, rfl⟩; exact hopt D hD⟩
  have hEMD : A.cost c = wganEMD pData pG := by
    rw [wganEMD_apply, wassersteinEDist_eq_ofReal_min_cost hpData hpG hA,
      ENNReal.toReal_ofReal (cost_dist_nonneg A)]
  refine ⟨DStar, hDStar_lip, hopt, hgreat.csSup_eq.symm, hval.trans hEMD,
    (hval.trans hEMD).trans (wganEMD_eq_sInf_couplingCost hpData hpG)⟩

/-- Kantorovich–Rubinstein identity equating the `1`-Lipschitz discriminator value to `wganEMD`. -/
theorem wgan_sSup_payoff_eq_wganEMD [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩) :
    sSup (wganPayoff pData pG '' wganLipDisc) = wganEMD pData pG := by
  obtain ⟨_, _, _, hSup, hEMD, _⟩ := lemma_wgan_opt_d hpData hpG
  exact hSup.symm.trans hEMD

/-- `wganEMD pData pG = 0` on `wganSimplex 𝒩` if and only if `pData = pG`. -/
theorem wganEMD_eq_zero_iff [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData pG : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpG : pG ∈ wganSimplex 𝒩) :
    wganEMD pData pG = 0 ↔ pData = pG := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hnnData, -⟩ := mem_wganSimplex_iff.mp hpData
    obtain ⟨hnnG, -⟩ := mem_wganSimplex_iff.mp hpG
    have hne := wganWassersteinEDist_ne_top hpData hpG
    have hed : TauCeti.wassersteinEDist 1
        (wganSimplexMeasure pData) (wganSimplexMeasure pG) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hne
    have : IsProbabilityMeasure (wganSimplexMeasure pData) := by
      rw [wganSimplexMeasure_eq_toMeasure hpData]
      infer_instance
    have hmeas_eq : wganSimplexMeasure pData = wganSimplexMeasure pG :=
      (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _).mp hed
    funext x
    have hx := congrArg (fun μ : Measure 𝒩 ↦ (μ {x}).toReal) hmeas_eq
    simpa [wganSimplexMeasure_eq_toMeasure hpData, wganSimplexMeasure_eq_toMeasure hpG,
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      ENNReal.toReal_ofReal (hnnData x), ENNReal.toReal_ofReal (hnnG x)] using hx
  · subst h
    simp [wganEMD_apply]

end OptDiscriminator

/-! ### 3. Optimal Generator for Fixed Discriminator (Lemma 15) -/

section OptGenerator

variable {𝒩 : Type*}

/-- Maximizer locus `S_{G_D^*} = {x : 𝒩 | ∀ x', D x' ≤ D x}` of a discriminator `D`. -/
def wganMaxDiscSet (D : 𝒩 → ℝ) : Set 𝒩 :=
  {x : 𝒩 | ∀ x' : 𝒩, D x' ≤ D x}

/-- Defining equality for `wganMaxDiscSet`. -/
theorem wganMaxDiscSet_def (D : 𝒩 → ℝ) :
    wganMaxDiscSet D = {x : 𝒩 | ∀ x' : 𝒩, D x' ≤ D x} := by
  unfold wganMaxDiscSet; rfl

@[simp, grind =]
theorem mem_wganMaxDiscSet_iff {D : 𝒩 → ℝ} {x : 𝒩} :
    x ∈ wganMaxDiscSet D ↔ ∀ x' : 𝒩, D x' ≤ D x := by
  rw [wganMaxDiscSet_def]; rfl

private lemma mem_wganMaxDiscSet_iff_eq_sup' [Fintype 𝒩] [Nonempty 𝒩] {D : 𝒩 → ℝ} {x : 𝒩} :
    x ∈ wganMaxDiscSet D ↔ D x = Finset.univ.sup' Finset.univ_nonempty D := by
  refine ⟨fun hx ↦ le_antisymm (Finset.le_sup' D (Finset.mem_univ x))
    (Finset.sup'_le Finset.univ_nonempty D fun x' _ ↦ hx x'), fun hx x' ↦ ?_⟩
  rw [hx]
  exact Finset.le_sup' D (Finset.mem_univ x')

private lemma isLeast_wganPayoff_simplex [Fintype 𝒩] [Nonempty 𝒩] (pData D : 𝒩 → ℝ) :
    IsLeast ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩)
      ((∑ x : 𝒩, pData x * D x) - Finset.univ.sup' Finset.univ_nonempty D) := by
  classical
  set Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty D
  obtain ⟨xStar, -, hxStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty D
  refine ⟨⟨Pi.single xStar 1, wgan_single_mem_simplex xStar, ?_⟩, ?_⟩
  · dsimp only
    rw [wganPayoff_eq_sub_sum]
    have hsum : ∑ x : 𝒩, (Pi.single xStar (1 : ℝ) : 𝒩 → ℝ) x * D x = Dmax := by
      rw [Finset.sum_eq_single xStar]
      · simp [Dmax, hxStar]
      · intro x _ hxne
        simp [Pi.single_eq_of_ne hxne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ xStar))
    rw [hsum]
  · rintro _ ⟨pG', hpG', rfl⟩
    obtain ⟨hnn, hsum⟩ := mem_wganSimplex_iff.mp hpG'
    dsimp only
    rw [wganPayoff_eq_sub_sum]
    have hle : ∑ x : 𝒩, pG' x * D x ≤ Dmax := by
      calc
        ∑ x : 𝒩, pG' x * D x ≤ ∑ x : 𝒩, pG' x * Dmax :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' D (Finset.mem_univ x)) (hnn x)
        _ = (∑ x : 𝒩, pG' x) * Dmax := (Finset.sum_mul _ _ _).symm
        _ = Dmax := by rw [hsum, one_mul]
    linarith

/-- Minimum payoff of `pG ↦ wganPayoff pData pG D` over `wganSimplex 𝒩`. -/
theorem wgan_sInf_payoff_eq [Fintype 𝒩] [Nonempty 𝒩] (pData D : 𝒩 → ℝ) :
    sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩) =
      (∑ x : 𝒩, pData x * D x) - Finset.univ.sup' Finset.univ_nonempty D :=
  (isLeast_wganPayoff_simplex pData D).csInf_eq

/-- **Lemma 15**: For a fixed discriminator `D`, a simplex
distribution `pG ∈ wganSimplex 𝒩` minimizes `wganPayoff pData · D` over `wganSimplex 𝒩` if and
only if its positive support is contained in `wganMaxDiscSet D`. -/
theorem lemma_wgan_opt_g [Fintype 𝒩] (pData D : 𝒩 → ℝ) {pG : 𝒩 → ℝ}
    (hpG : pG ∈ wganSimplex 𝒩) :
    (∀ pG' ∈ wganSimplex 𝒩, wganPayoff pData pG D ≤ wganPayoff pData pG' D) ↔
      ∀ x : 𝒩, 0 < pG x → x ∈ wganMaxDiscSet D := by
  have : Nonempty 𝒩 := nonempty_of_mem_wganSimplex hpG
  obtain ⟨hnnG, hsumG⟩ := mem_wganSimplex_iff.mp hpG
  set Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty D
  have hleast := isLeast_wganPayoff_simplex pData D
  have hmin_iff :
      (∀ pG' ∈ wganSimplex 𝒩, wganPayoff pData pG D ≤ wganPayoff pData pG' D) ↔
        wganPayoff pData pG D = (∑ x : 𝒩, pData x * D x) - Dmax := by
    refine ⟨fun h ↦ le_antisymm ?_ (hleast.2 ⟨pG, hpG, rfl⟩), fun heq pG' hpG' ↦ ?_⟩
    · obtain ⟨pG₀, hpG₀, hval₀⟩ := hleast.1
      exact (h pG₀ hpG₀).trans_eq hval₀
    · rw [heq]
      exact hleast.2 ⟨pG', hpG', rfl⟩
  rw [hmin_iff, wganPayoff_eq_sub_sum]
  have hdiff :
      (∑ x : 𝒩, pData x * D x) - ∑ x : 𝒩, pG x * D x =
          (∑ x : 𝒩, pData x * D x) - Dmax ↔
        ∑ x : 𝒩, pG x * (Dmax - D x) = 0 := by
    have hexpand : ∑ x : 𝒩, pG x * (Dmax - D x) = Dmax - ∑ x : 𝒩, pG x * D x := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumG, one_mul]
    rw [hexpand]
    constructor <;> intro h <;> linarith
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (hnnG x) (sub_nonneg.mpr (Finset.le_sup' D (Finset.mem_univ x)))]
  refine ⟨fun h x hxpos ↦ ?_, fun h x _ ↦ ?_⟩
  · rw [mem_wganMaxDiscSet_iff_eq_sup']
    have hzero := (mul_eq_zero.mp (h x (Finset.mem_univ x))).resolve_left hxpos.ne'
    linarith
  · rcases eq_or_lt_of_le (hnnG x) with hx0 | hxpos
    · rw [← hx0, zero_mul]
    · have hxmem : D x = Dmax := mem_wganMaxDiscSet_iff_eq_sup'.mp (h x hxpos)
      rw [hxmem, sub_self, mul_zero]

end OptGenerator

/-! ### 4. Min-Max Generator (Lemma 16) -/

section MinMaxGenerator

variable {𝒩 : Type*}

private lemma continuousOn_wganEMD_simplex [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) :
    ContinuousOn (fun pG ↦ wganEMD pData pG) (wganSimplex 𝒩) := by
  have : Nonempty 𝒩 := nonempty_of_mem_wganSimplex hpData
  obtain ⟨x₀⟩ := ‹Nonempty 𝒩›
  set L : ℝ := ∑ x : 𝒩, dist x x₀
  have hL : 0 ≤ L := Finset.sum_nonneg fun x _ ↦ dist_nonneg
  have hsub_le : ∀ {p₁ p₂ : 𝒩 → ℝ}, p₁ ∈ wganSimplex 𝒩 → p₂ ∈ wganSimplex 𝒩 →
      wganEMD pData p₁ - wganEMD pData p₂ ≤ L * dist p₁ p₂ := by
    intro p₁ p₂ hp₁ hp₂
    obtain ⟨D₁, hD₁, _, _, hEMD₁, _⟩ := lemma_wgan_opt_d hpData hp₁
    obtain ⟨D₂, _, hopt₂, _, hEMD₂, _⟩ := lemma_wgan_opt_d hpData hp₂
    let D₁' : 𝒩 → ℝ := fun x ↦ D₁ x - D₁ x₀
    have hD₁'_lip : D₁' ∈ wganLipDisc := wgan_sub_const_mem_lipDisc hD₁ (D₁ x₀)
    have hpay₁ : wganEMD pData p₁ = wganPayoff pData p₁ D₁' := by
      simpa [D₁', sub_eq_add_neg] using
        (wganPayoff_add_const hpData hp₁ D₁ (-D₁ x₀)).trans hEMD₁ |>.symm
    have hpay₂ : wganPayoff pData p₂ D₁' ≤ wganEMD pData p₂ :=
      (hopt₂ D₁' hD₁'_lip).trans_eq hEMD₂
    calc
      wganEMD pData p₁ - wganEMD pData p₂
        ≤ wganPayoff pData p₁ D₁' - wganPayoff pData p₂ D₁' := by linarith
      _ = ∑ x : 𝒩, (p₂ x - p₁ x) * D₁' x := by
          simp only [wganPayoff_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x : 𝒩, |p₂ x - p₁ x| * |D₁' x| :=
          Finset.sum_le_sum fun x _ ↦ by
            simpa only [abs_mul] using le_abs_self ((p₂ x - p₁ x) * D₁' x)
      _ ≤ ∑ x : 𝒩, dist p₁ p₂ * dist x x₀ := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul ?_ (hD₁ x x₀) (abs_nonneg _) dist_nonneg
          rw [abs_sub_comm, ← Real.dist_eq]
          exact dist_le_pi_dist p₁ p₂ x
      _ = L * dist p₁ p₂ := by rw [← Finset.mul_sum, mul_comm]
  have hlip : LipschitzOnWith (⟨L, hL⟩ : ℝ≥0)
      (fun pG ↦ wganEMD pData pG) (wganSimplex 𝒩) := by
    refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
    change dist (wganEMD pData p₁) (wganEMD pData p₂) ≤ L * dist p₁ p₂
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hsub_le hp₁ hp₂, by simpa only [dist_comm] using hsub_le hp₂ hp₁⟩
  exact hlip.continuousOn

/-- **Lemma 16**: Over any generator family
`𝒢 ⊆ wganSimplex 𝒩`, a generator `pGStar ∈ 𝒢` minimizes the worst-case `1`-Lipschitz payoff
`sSup (wganPayoff pData · '' wganLipDisc)` if and only if it minimizes `wganEMD pData ·`. -/
theorem lemma_wgan_opt_maxmin [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : 𝒢 ⊆ wganSimplex 𝒩)
    {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢) :
    (∀ pG ∈ 𝒢,
        sSup (wganPayoff pData pGStar '' wganLipDisc) ≤
          sSup (wganPayoff pData pG '' wganLipDisc)) ↔
      ∀ pG ∈ 𝒢, wganEMD pData pGStar ≤ wganEMD pData pG := by
  refine ⟨fun h pG hpG ↦ ?_, fun h pG hpG ↦ ?_⟩
  · simpa only [wgan_sSup_payoff_eq_wganEMD hpData (h𝒢 hpGStar),
      wgan_sSup_payoff_eq_wganEMD hpData (h𝒢 hpG)] using h pG hpG
  · simpa only [wgan_sSup_payoff_eq_wganEMD hpData (h𝒢 hpGStar),
      wgan_sSup_payoff_eq_wganEMD hpData (h𝒢 hpG)] using h pG hpG

/-- Existence of a min-max WGAN generator over any nonempty compact `𝒢 ⊆ wganSimplex 𝒩`. -/
theorem wgan_exists_opt_maxmin [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : 𝒢 ⊆ wganSimplex 𝒩)
    (h𝒢ne : 𝒢.Nonempty) (h𝒢comp : IsCompact 𝒢) :
    ∃ pGStar ∈ 𝒢,
      (∀ pG ∈ 𝒢,
        sSup (wganPayoff pData pGStar '' wganLipDisc) ≤
          sSup (wganPayoff pData pG '' wganLipDisc)) ∧
      ∀ pG ∈ 𝒢, wganEMD pData pGStar ≤ wganEMD pData pG := by
  obtain ⟨pGStar, hpGStar, hmin⟩ := h𝒢comp.exists_isMinOn h𝒢ne
    ((continuousOn_wganEMD_simplex hpData).mono h𝒢)
  exact ⟨pGStar, hpGStar, (lemma_wgan_opt_maxmin hpData h𝒢 hpGStar).mpr hmin, hmin⟩

/-- In the realizable case `pData ∈ 𝒢 ⊆ wganSimplex 𝒩`, `pData` is the unique min-max generator
in `𝒢` and attains min-max value `0`. -/
theorem wgan_opt_maxmin_realizable [Fintype 𝒩] [MetricSpace 𝒩]
    [MeasurableSpace 𝒩] [BorelSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : 𝒢 ⊆ wganSimplex 𝒩)
    (hreal : pData ∈ 𝒢) :
    sSup (wganPayoff pData pData '' wganLipDisc) = 0 ∧
      wganEMD pData pData = 0 ∧
      ∀ pGStar ∈ 𝒢,
        ((∀ pG ∈ 𝒢,
            sSup (wganPayoff pData pGStar '' wganLipDisc) ≤
              sSup (wganPayoff pData pG '' wganLipDisc)) ↔
          pGStar = pData) := by
  have hemd0 : wganEMD pData pData = 0 := (wganEMD_eq_zero_iff hpData hpData).mpr rfl
  have hsup0 : sSup (wganPayoff pData pData '' wganLipDisc) = 0 :=
    (wgan_sSup_payoff_eq_wganEMD hpData hpData).trans hemd0
  refine ⟨hsup0, hemd0, fun pGStar hpGStar ↦ ?_⟩
  rw [lemma_wgan_opt_maxmin hpData h𝒢 hpGStar]
  refine ⟨fun h ↦ ?_, fun h pG _ ↦ ?_⟩
  · have hle0 : wganEMD pData pGStar ≤ 0 := (h pData hreal).trans_eq hemd0
    have heq0 : wganEMD pData pGStar = 0 := le_antisymm hle0 (wganEMD_nonneg pData pGStar)
    exact ((wganEMD_eq_zero_iff hpData (h𝒢 hpGStar)).mp heq0).symm
  · rw [h, hemd0]
    exact wganEMD_nonneg pData pG

end MinMaxGenerator

/-! ### 5. Max-Min Constant Discriminator (Lemma 17) -/

section MaxMinDiscriminator

variable {𝒩 : Type*}

private lemma sInf_wganPayoff_nonpos [Fintype 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (D : 𝒩 → ℝ) :
    sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩) ≤ 0 := by
  have : Nonempty 𝒩 := nonempty_of_mem_wganSimplex hpData
  obtain ⟨hnnData, hsumData⟩ := mem_wganSimplex_iff.mp hpData
  rw [wgan_sInf_payoff_eq]
  set Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty D
  have hle : ∑ x : 𝒩, pData x * D x ≤ Dmax := by
    calc
      ∑ x : 𝒩, pData x * D x ≤ ∑ x : 𝒩, pData x * Dmax :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' D (Finset.mem_univ x)) (hnnData x)
      _ = (∑ x : 𝒩, pData x) * Dmax := (Finset.sum_mul _ _ _).symm
      _ = Dmax := by rw [hsumData, one_mul]
  linarith

/-- Every constant discriminator `fun _ : 𝒩 ↦ c` is `1`-Lipschitz and maximizes the worst-case
generator payoff over `wganLipDisc` with value `0`. -/
theorem wgan_opt_minmax_const [Fintype 𝒩] [PseudoMetricSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (c : ℝ) :
    (fun _ : 𝒩 ↦ c) ∈ wganLipDisc ∧
      sInf ((fun pG ↦ wganPayoff pData pG (fun _ ↦ c)) '' wganSimplex 𝒩) = 0 ∧
      ∀ D' ∈ wganLipDisc,
        sInf ((fun pG ↦ wganPayoff pData pG D') '' wganSimplex 𝒩) ≤
          sInf ((fun pG ↦ wganPayoff pData pG (fun _ ↦ c)) '' wganSimplex 𝒩) := by
  have : Nonempty 𝒩 := nonempty_of_mem_wganSimplex hpData
  obtain ⟨-, hsumData⟩ := mem_wganSimplex_iff.mp hpData
  have hval : sInf ((fun pG ↦ wganPayoff pData pG (fun _ ↦ c)) '' wganSimplex 𝒩) = 0 := by
    rw [wgan_sInf_payoff_eq]
    simp [← Finset.sum_mul, hsumData]
  exact ⟨wgan_const_mem_lipDisc c, hval, fun D' _ ↦ hval.symm ▸ sInf_wganPayoff_nonpos hpData D'⟩

/-- When `pData` has strictly positive support everywhere on `𝒩`, a discriminator `D : 𝒩 → ℝ`
maximizes `D ↦ sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩)` over `wganLipDisc` if
and only if `D` is constant. -/
theorem wgan_opt_minmax_iff_const [Fintype 𝒩] [PseudoMetricSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) (hpPos : ∀ x : 𝒩, 0 < pData x)
    {D : 𝒩 → ℝ} :
    (∀ D' ∈ wganLipDisc,
        sInf ((fun pG ↦ wganPayoff pData pG D') '' wganSimplex 𝒩) ≤
          sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩)) ↔
      ∃ c : ℝ, ∀ x : 𝒩, D x = c := by
  have : Nonempty 𝒩 := nonempty_of_mem_wganSimplex hpData
  obtain ⟨hnnData, hsumData⟩ := mem_wganSimplex_iff.mp hpData
  refine ⟨fun hmax ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h0 := (wgan_opt_minmax_const hpData 0).2.1
    have hge0 : 0 ≤ sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩) :=
      h0 ▸ hmax (fun _ ↦ 0) (wgan_const_mem_lipDisc 0)
    have heq0 : sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩) = 0 :=
      le_antisymm (sInf_wganPayoff_nonpos hpData D) hge0
    rw [wgan_sInf_payoff_eq] at heq0
    set Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty D
    have hsum0 : ∑ x : 𝒩, pData x * (Dmax - D x) = 0 := by
      have hexp : ∑ x : 𝒩, pData x * (Dmax - D x) = Dmax - ∑ x : 𝒩, pData x * D x := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumData, one_mul]
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hnnData x)
        (sub_nonneg.mpr (Finset.le_sup' D (Finset.mem_univ x)))).mp hsum0
    refine ⟨Dmax, fun x ↦ ?_⟩
    have hzero := (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left (hpPos x).ne'
    linarith
  · have hfun : D = fun _ ↦ c := funext hc
    rw [hfun]
    exact (wgan_opt_minmax_const hpData c).2.2

/-- **Lemma 17**: Every constant function `fun _ : 𝒩 ↦ c`
belongs to `wganLipDisc` and maximizes `D ↦ sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex)`
over `wganLipDisc` with max-min value `0`; moreover, when `∀ x, 0 < pData x`, constant functions
are the unique max-min discriminators in `wganLipDisc`. -/
theorem lemma_wgan_opt_minmax [Fintype 𝒩] [PseudoMetricSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) :
    (∀ c : ℝ,
        (fun _ : 𝒩 ↦ c) ∈ wganLipDisc ∧
          sInf ((fun pG ↦ wganPayoff pData pG (fun _ ↦ c)) '' wganSimplex 𝒩) = 0 ∧
          ∀ D' ∈ wganLipDisc,
            sInf ((fun pG ↦ wganPayoff pData pG D') '' wganSimplex 𝒩) ≤
              sInf ((fun pG ↦ wganPayoff pData pG (fun _ ↦ c)) '' wganSimplex 𝒩)) ∧
      sSup ((fun D ↦ sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩)) ''
        wganLipDisc) = 0 ∧
      ((∀ x : 𝒩, 0 < pData x) →
        ∀ D ∈ wganLipDisc,
          ((∀ D' ∈ wganLipDisc,
              sInf ((fun pG ↦ wganPayoff pData pG D') '' wganSimplex 𝒩) ≤
                sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩)) ↔
            ∃ c : ℝ, ∀ x : 𝒩, D x = c)) := by
  have h0 := wgan_opt_minmax_const hpData 0
  have hgreat : IsGreatest
      ((fun D ↦ sInf ((fun pG ↦ wganPayoff pData pG D) '' wganSimplex 𝒩)) '' wganLipDisc) 0 :=
    ⟨⟨fun _ ↦ 0, h0.1, h0.2.1⟩, by
      rintro _ ⟨D', hD', rfl⟩
      exact sInf_wganPayoff_nonpos hpData D'⟩
  exact ⟨wgan_opt_minmax_const hpData, hgreat.csSup_eq,
    fun hpPos D _ ↦ wgan_opt_minmax_iff_const hpData hpPos⟩

/-- Realizable WGAN saddle-point property: when `pData ∈ 𝒢 ⊆ wganSimplex 𝒩`, `(pData, fun _ ↦ c)`
is a von Neumann saddle point of `wganPayoff pData` on `𝒢 × wganLipDisc` with value `0`. -/
theorem wgan_saddlePoint_realizable [Fintype 𝒩] [PseudoMetricSpace 𝒩] {pData : 𝒩 → ℝ}
    (hpData : pData ∈ wganSimplex 𝒩) {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : 𝒢 ⊆ wganSimplex 𝒩)
    (hreal : pData ∈ 𝒢) (c : ℝ) :
    pData ∈ 𝒢 ∧ (fun _ : 𝒩 ↦ c) ∈ wganLipDisc ∧
      wganPayoff pData pData (fun _ ↦ c) = 0 ∧
      (∀ D ∈ wganLipDisc,
        wganPayoff pData pData D ≤ wganPayoff pData pData (fun _ ↦ c)) ∧
      ∀ pG ∈ 𝒢,
        wganPayoff pData pData (fun _ ↦ c) ≤ wganPayoff pData pG (fun _ ↦ c) := by
  refine ⟨hreal, wgan_const_mem_lipDisc c, wganPayoff_self pData (fun _ ↦ c), fun D _ ↦ ?_,
    fun pG hpG ↦ ?_⟩
  · simp
  · rw [wganPayoff_self, wganPayoff_const hpData (h𝒢 hpG) c]

end MaxMinDiscriminator

/-! ### 6. Concrete Non-Vacuity Verification on `Fin 2` -/

section SanityFin2

/-- Standard `0`/`1` metric on `Fin 2` compatible with its discrete Borel topology. -/
@[instance_reducible]
noncomputable scoped instance wganInstMetricSpaceFin2 : MetricSpace (Fin 2) where
  toPseudoMetricSpace := PseudoMetricSpace.ofDistTopology
    (fun i j : Fin 2 ↦ if i = j then 0 else 1)
    (fun i ↦ by simp)
    (fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm])
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
      by_cases hxy : x = y
      · exact hxy ▸ hx
      · simp [hxy] at hy
        linarith⟩, fun _ ↦ isOpen_discrete s⟩)
  eq_of_dist_eq_zero {i j} h := by
    by_contra hij
    change (if i = j then (0 : ℝ) else 1) = 0 at h
    simp [hij] at h

/-- Concrete strictly positive target distribution `(3/4, 1/4)` on `Fin 2`. -/
noncomputable def wganFin2Data : Fin 2 → ℝ :=
  ![3 / 4, 1 / 4]

/-- Concrete generator distribution `(1/4, 3/4)` on `Fin 2`. -/
noncomputable def wganFin2Gen : Fin 2 → ℝ :=
  ![1 / 4, 3 / 4]

/-- Defining equality for `wganFin2Data`. -/
theorem wganFin2Data_def : wganFin2Data = ![3 / 4, 1 / 4] := by
  unfold wganFin2Data; rfl

/-- Defining equality for `wganFin2Gen`. -/
theorem wganFin2Gen_def : wganFin2Gen = ![1 / 4, 3 / 4] := by
  unfold wganFin2Gen; rfl

/-- Non-vacuity verification on `Fin 2`: `wganFin2Data` and `wganFin2Gen` belong to
`wganSimplex (Fin 2)` with strictly positive `wganFin2Data`, have non-zero Earth Mover's Distance
`wganEMD wganFin2Data wganFin2Gen = 1 / 2`, and instantiate `lemma_wgan_opt_d` and
`lemma_wgan_opt_minmax`. -/
theorem wgan_fin2_sanity :
    wganFin2Data ∈ wganSimplex (Fin 2) ∧
      (∀ x : Fin 2, 0 < wganFin2Data x) ∧
      wganFin2Gen ∈ wganSimplex (Fin 2) ∧
      wganEMD wganFin2Data wganFin2Gen = 1 / 2 ∧
      (∃ DStar ∈ wganLipDisc (𝒩 := Fin 2),
        (∀ D ∈ wganLipDisc, wganPayoff wganFin2Data wganFin2Gen D ≤
          wganPayoff wganFin2Data wganFin2Gen DStar) ∧
        wganPayoff wganFin2Data wganFin2Gen DStar = 1 / 2) ∧
      ∀ D ∈ wganLipDisc (𝒩 := Fin 2),
        ((∀ D' ∈ wganLipDisc,
            sInf ((fun pG ↦ wganPayoff wganFin2Data pG D') '' wganSimplex (Fin 2)) ≤
              sInf ((fun pG ↦ wganPayoff wganFin2Data pG D) '' wganSimplex (Fin 2))) ↔
          ∃ c : ℝ, ∀ x : Fin 2, D x = c) := by
  have hpData : wganFin2Data ∈ wganSimplex (Fin 2) := by
    rw [mem_wganSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [wganFin2Data]; norm_num
    · simp [Fin.sum_univ_two, wganFin2Data]
      norm_num
  have hpPos : ∀ x : Fin 2, 0 < wganFin2Data x := fun i ↦ by
    fin_cases i <;> simp [wganFin2Data]
  have hpGen : wganFin2Gen ∈ wganSimplex (Fin 2) := by
    rw [mem_wganSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [wganFin2Gen]; norm_num
    · simp [Fin.sum_univ_two, wganFin2Gen]
      norm_num
  obtain ⟨DStar, hDStar_lip, hDStar_opt, -, hDStar_emd, -⟩ :=
    lemma_wgan_opt_d hpData hpGen
  have hdist01 : dist (0 : Fin 2) (1 : Fin 2) = 1 := rfl
  let D₀ : Fin 2 → ℝ := ![1, 0]
  have hD₀_lip : D₀ ∈ wganLipDisc := by
    intro i j
    fin_cases i <;> fin_cases j <;> change _ ≤ (if _ = _ then (0 : ℝ) else 1) <;>
      simp [D₀]
  have hpay_D₀ : wganPayoff wganFin2Data wganFin2Gen D₀ = 1 / 2 := by
    simp [wganPayoff_apply, Fin.sum_univ_two, wganFin2Data, wganFin2Gen, D₀]
    norm_num
  have hpay_le : wganPayoff wganFin2Data wganFin2Gen DStar ≤ 1 / 2 := by
    have hlip01 := (abs_sub_le_iff.mp (hDStar_lip 0 1)).1
    rw [hdist01] at hlip01
    have hexp : wganPayoff wganFin2Data wganFin2Gen DStar = (DStar 0 - DStar 1) / 2 := by
      simp only [wganPayoff_apply, Fin.sum_univ_two, wganFin2Data, wganFin2Gen]
      norm_num
      ring
    linarith
  have hpay_ge : 1 / 2 ≤ wganPayoff wganFin2Data wganFin2Gen DStar :=
    hpay_D₀ ▸ hDStar_opt D₀ hD₀_lip
  have hval : wganPayoff wganFin2Data wganFin2Gen DStar = 1 / 2 :=
    le_antisymm hpay_le hpay_ge
  have hemd : wganEMD wganFin2Data wganFin2Gen = 1 / 2 :=
    hDStar_emd.symm.trans hval
  exact ⟨hpData, hpPos, hpGen, hemd, ⟨DStar, hDStar_lip, hDStar_opt, hval⟩,
    (lemma_wgan_opt_minmax hpData).2.2 hpPos⟩

end SanityFin2

end Papers.arxiv_2101_05248
