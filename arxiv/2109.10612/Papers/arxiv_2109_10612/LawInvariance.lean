module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.RiskMeasure
public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Law Invariance and Quantile Transport to $((0, 1), \mathcal{B}, m)$

This module formalizes law invariance (rearrangement invariance) of coherent risk measures and
transport of probability laws on $\mathbb{R}$ to quantile functions on the standard atomless
unit interval $((0, 1), \mathcal{B}, m)$ (`unitProbMeasure`), as in Section 1 (`lines 214, 220`)
and Section 2 (`lines 249–252`) of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`).

## Main declarations

* `Papers.arxiv_2109_10612.unitProbMeasure`
* `Papers.arxiv_2109_10612.memOrlicz_comp_map_iff`
* `Papers.arxiv_2109_10612.luxemburgNorm_comp_map_eq`
* `Papers.arxiv_2109_10612.ScenarioSet.IsLawInvariant`
* `Papers.arxiv_2109_10612.ScenarioSet.lawRisk`
* `Papers.arxiv_2109_10612.ScenarioSet.lawRisk_eq_risk`
* `Papers.arxiv_2109_10612.ScenarioSet.IsRearrangementClosed`
* `Papers.arxiv_2109_10612.ScenarioSet.isLawInvariant_iff_isRearrangementClosed`
* `Papers.arxiv_2109_10612.ScenarioSet.lawRisk_eq_risk_quantile_comp`
* `Papers.arxiv_2109_10612.ScenarioSet.abs_lawRisk_sub_le_quantile`

## Source correspondence

* `main.tex`, Section 1 (`lines 214, 220`) and Section 2
  (`lines 249–252`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

/-- **Delbaen Section 1 (`line 214`)**: The canonical atomless probability space
$((0, 1), \mathcal{B}, m)$ realized as `volume.restrict (Set.Ioo (0 : ℝ) 1)`. -/
def unitProbMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

theorem unitProbMeasure_def :
    unitProbMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rfl

instance instIsProbabilityMeasureUnitProbMeasure : IsProbabilityMeasure unitProbMeasure := by
  refine ⟨?_⟩
  simp [unitProbMeasure_def]

instance instIsAtomlessUnitProbMeasure : IsAtomless unitProbMeasure := by
  rw [unitProbMeasure_def]
  exact IsAtomless.restrict measurableSet_Ioo

/-- Pushing a measurable function `f : α → ℝ` back along a measure-preserving map `U : Ω → α`
preserves its extended Luxemburg norm. -/
theorem eLuxemburgNorm_comp_map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {U : Ω → α} (hU : Measurable U) (hmap : P.map U = μ)
    {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) {f : α → ℝ} (hf : Measurable f) :
    eLuxemburgNorm (toYoungFunction Ψ) (f ∘ U) P = eLuxemburgNorm (toYoungFunction Ψ) f μ := by
  have hlint : ∀ c : ℝ≥0,
      ∫⁻ ω, toYoungFunction Ψ (‖(f ∘ U) ω‖₊ / c) ∂P =
        ∫⁻ x, toYoungFunction Ψ (‖f x‖₊ / c) ∂μ := by
    intro c
    have hmeas : Measurable (fun x : α ↦ toYoungFunction Ψ (‖f x‖₊ / c)) :=
      hΨ.isYoungFunction.measurable.comp (hf.nnNorm.div_const c)
    rw [← hmap, lintegral_map hmeas hU]
    rfl
  simp only [eLuxemburgNorm_def, hlint]

/-- Pushing a measurable function `f : α → ℝ` back along a measure-preserving map `U : Ω → α`
preserves Luxemburg norm `luxemburgNorm`. -/
theorem luxemburgNorm_comp_map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {U : Ω → α} (hU : Measurable U) (hmap : P.map U = μ)
    {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) {f : α → ℝ} (hf : Measurable f) :
    luxemburgNorm Ψ (f ∘ U) P = luxemburgNorm Ψ f μ := by
  rw [luxemburgNorm_def, luxemburgNorm_def, eLuxemburgNorm_comp_map_eq hU hmap hΨ hf]

/-- Pushing a measurable function `f : α → ℝ` back along a measure-preserving map `U : Ω → α`
preserves membership in $L^\Psi$. -/
theorem memOrlicz_comp_map_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {U : Ω → α} (hU : Measurable U) (hmap : P.map U = μ)
    {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) {f : α → ℝ} (hf : Measurable f) :
    MemOrlicz (toYoungFunction Ψ) (f ∘ U) P ↔ MemOrlicz (toYoungFunction Ψ) f μ := by
  rw [memOrlicz_iff, memOrlicz_iff, eLuxemburgNorm_comp_map_eq hU hmap hΨ hf]
  exact ⟨fun h ↦ ⟨hf.aestronglyMeasurable, h.2⟩,
    fun h ↦ ⟨(hf.comp hU).aestronglyMeasurable, h.2⟩⟩

namespace ScenarioSet

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : ScenarioSet Ω P)

/-- **Delbaen Section 1 (`line 220`) & Section 2 (`line 249`)**: A scenario set $\mathcal{S}$
is law invariant (rearrangement invariant) if $\rho(\eta) = \rho(\eta')$ whenever measurable
$\eta, \eta' : \Omega \to \mathbb{R}$ have the same distribution under $\mathbb{P}$. -/
def IsLawInvariant : Prop :=
  ∀ {η η' : Ω → ℝ}, Measurable η → Measurable η' → P.map η = P.map η' → S.risk η = S.risk η'

/-- **Delbaen Section 2 (`line 252`)**: For a law-invariant scenario set $\mathcal{S}$ on an
atomless probability space $(\Omega, \mathcal{F}, \mathbb{P})$ and a probability measure $\mu$ on
$\mathbb{R}$, $\rho(\mu)$ is defined as $\rho(\eta)$ for any measurable $\eta : \Omega \to
\mathbb{R}$ with distribution $\mu$. -/
def lawRisk [IsProbabilityMeasure P] [IsAtomless P] (μ : ProbabilityMeasure ℝ) : ℝ :=
  S.risk (Classical.choose (IsAtomless.exists_measurable_map_eq P (μ : Measure ℝ)))

theorem lawRisk_exists_eq [IsProbabilityMeasure P] [IsAtomless P] (μ : ProbabilityMeasure ℝ) :
    ∃ η : Ω → ℝ, Measurable η ∧ P.map η = μ ∧ S.lawRisk μ = S.risk η :=
  ⟨_, (Classical.choose_spec (IsAtomless.exists_measurable_map_eq P (μ : Measure ℝ))).1,
    (Classical.choose_spec (IsAtomless.exists_measurable_map_eq P (μ : Measure ℝ))).2, rfl⟩

theorem lawRisk_eq_risk [IsProbabilityMeasure P] [IsAtomless P] (hlaw : S.IsLawInvariant)
    {μ : ProbabilityMeasure ℝ} {η : Ω → ℝ} (hη : Measurable η) (hmap : P.map η = μ) :
    S.lawRisk μ = S.risk η := by
  have hspec := Classical.choose_spec (IsAtomless.exists_measurable_map_eq P (μ : Measure ℝ))
  exact hlaw hspec.1 hη (hspec.2.trans hmap.symm)

/-- **Delbaen Section 1 (`line 220`)**: Rearrangement invariance of $\mathcal{S}$ — if $h \in
\mathcal{S}$ is measurable and $g : \Omega \to \mathbb{R}$ is measurable with the same
distribution under $\mathbb{P}$, then $g \in \mathcal{S}$. -/
def IsRearrangementClosed : Prop :=
  ∀ {h : Ω → ℝ} {g : Ω → ℝ}, h ∈ S.densities → Measurable h → Measurable g →
    P.map g = P.map h → g ∈ S.densities

theorem isRearrangementClosed_def :
    S.IsRearrangementClosed ↔
      ∀ {h : Ω → ℝ} {g : Ω → ℝ}, h ∈ S.densities → Measurable h → Measurable g →
        P.map g = P.map h → g ∈ S.densities :=
  Iff.rfl

/-- **Delbaen Section 2 (`lines 252, 257`)**: If `U : Ω → ℝ` is uniform on `(0, 1)` under `P`,
then `(μ : Measure ℝ).quantile ∘ U` has distribution `μ`, so $\rho(\mu) = \rho(q_\mu \circ U)$. -/
theorem lawRisk_eq_risk_quantile_comp [IsProbabilityMeasure P] [IsAtomless P]
    (hlaw : S.IsLawInvariant) {U : Ω → ℝ} (hU : Measurable U)
    (hU_map : P.map U = unitProbMeasure) (μ : ProbabilityMeasure ℝ) :
    S.lawRisk μ = S.risk ((μ : Measure ℝ).quantile ∘ U) := by
  have hq_meas : Measurable (μ : Measure ℝ).quantile := Measure.measurable_quantile _
  have hcomp_map : P.map ((μ : Measure ℝ).quantile ∘ U) = (μ : Measure ℝ) := by
    calc P.map ((μ : Measure ℝ).quantile ∘ U)
        = (P.map U).map (μ : Measure ℝ).quantile := (Measure.map_map hq_meas hU).symm
      _ = unitProbMeasure.map (μ : Measure ℝ).quantile := by rw [hU_map]
      _ = (μ : Measure ℝ) := Measure.map_quantile_volume_Ioo _
  exact S.lawRisk_eq_risk hlaw (hq_meas.comp hU) hcomp_map

/-- **Delbaen Section 2 (`lines 240, 255–257`)**: Quantile Luxemburg-norm Lipschitz bound for a
law-invariant risk measure $\rho$:
$|\rho(\mu_1) - \rho(\mu_2)| \le 2 (\sup_{h \in \mathcal{S}} \|h\|_\Phi)
\|q_{\mu_1} - q_{\mu_2}\|_{L^\Psi((0,1), m)}$. -/
theorem abs_lawRisk_sub_le_quantile [IsProbabilityMeasure P] [IsAtomless P]
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ) (hlaw : S.IsLawInvariant)
    (μ₁ μ₂ : ProbabilityMeasure ℝ)
    (hq₁ : MemOrlicz (toYoungFunction (nComplement Φ)) (μ₁ : Measure ℝ).quantile unitProbMeasure)
    (hq₂ : MemOrlicz (toYoungFunction (nComplement Φ)) (μ₂ : Measure ℝ).quantile unitProbMeasure) :
    |S.lawRisk μ₁ - S.lawRisk μ₂| ≤
      2 * S.orliczSupNorm Φ *
        luxemburgNorm (nComplement Φ)
          ((μ₁ : Measure ℝ).quantile - (μ₂ : Measure ℝ).quantile) unitProbMeasure := by
  obtain ⟨U, hU, _, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  have hq₁_m : Measurable (μ₁ : Measure ℝ).quantile := Measure.measurable_quantile _
  have hq₂_m : Measurable (μ₂ : Measure ℝ).quantile := Measure.measurable_quantile _
  rw [S.lawRisk_eq_risk_quantile_comp hlaw hU hU_map μ₁,
    S.lawRisk_eq_risk_quantile_comp hlaw hU hU_map μ₂]
  have h1 := (memOrlicz_comp_map_iff hU hU_map hΦ.nComplement hq₁_m).mpr hq₁
  have h2 := (memOrlicz_comp_map_iff hU hU_map hΦ.nComplement hq₂_m).mpr hq₂
  have hsub_eq : (μ₁ : Measure ℝ).quantile ∘ U - (μ₂ : Measure ℝ).quantile ∘ U =
      ((μ₁ : Measure ℝ).quantile - (μ₂ : Measure ℝ).quantile) ∘ U := by
    ext ω; rfl
  have hnorm_eq : luxemburgNorm (nComplement Φ)
      ((μ₁ : Measure ℝ).quantile ∘ U - (μ₂ : Measure ℝ).quantile ∘ U) P =
      luxemburgNorm (nComplement Φ)
        ((μ₁ : Measure ℝ).quantile - (μ₂ : Measure ℝ).quantile) unitProbMeasure := by
    rw [hsub_eq]
    exact luxemburgNorm_comp_map_eq hU hU_map hΦ.nComplement (hq₁_m.sub hq₂_m)
  rw [← hnorm_eq]
  exact S.abs_risk_sub_le hΦ hS h1 h2

end

private lemma exists_measure_preserving_partition_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXZ : P.map Z = P.map X) (hY_int : Integrable Y P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = P.map Y ∧
      (Integrable (fun ω ↦ X ω * Y ω) P ↔ Integrable (fun ω ↦ Z ω * W ω) P) ∧
      |∫ ω, X ω * Y ω ∂P - ∫ ω, Z ω * W ω ∂P| ≤ 2 * δ * ∫ ω, |Y ω| ∂P := by
  let kOf : ℝ → ℤ := fun x ↦ ⌊x / δ⌋
  let I : ℤ → Set ℝ := fun k ↦ Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  have hI_meas : ∀ k : ℤ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ico
  have hI_mem : ∀ x : ℝ, x ∈ I (kOf x) := by
    intro x
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
    · exact (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  have hI_eq : ∀ (x : ℝ) (k : ℤ), x ∈ I k ↔ kOf x = k := by
    intro x k
    refine ⟨fun hx ↦ Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr hx.1, (div_lt_iff₀ hδ).mpr hx.2⟩,
      fun h ↦ h ▸ hI_mem x⟩
  have hkOf_meas : Measurable kOf := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : kOf ⁻¹' {k} = I k := by
      ext x; simp only [mem_preimage, mem_singleton_iff, hI_eq]
    rw [hpre]
    exact hI_meas k
  let A : ℤ → Set Ω := fun k ↦ Z ⁻¹' I k
  let B : ℤ → Set Ω := fun k ↦ X ⁻¹' I k
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦ hZ (hI_meas k)
  have hB_m : ∀ k, MeasurableSet (B k) := fun k ↦ hX (hI_meas k)
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (((hI_eq (Z ω) i).mp hi).symm.trans ((hI_eq (Z ω) j).mp hj))
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (((hI_eq (X ω) i).mp hi).symm.trans ((hI_eq (X ω) j).mp hj))
  have hA_uni : (⋃ k : ℤ, A k) = univ :=
    eq_univ_iff_forall.mpr fun ω ↦ mem_iUnion.mpr ⟨kOf (Z ω), hI_mem (Z ω)⟩
  have hB_uni : (⋃ k : ℤ, B k) = univ :=
    eq_univ_iff_forall.mpr fun ω ↦ mem_iUnion.mpr ⟨kOf (X ω), hI_mem (X ω)⟩
  have hAB_meas : ∀ k : ℤ, P (A k) = P (B k) := by
    intro k
    change P (Z ⁻¹' I k) = P (X ⁻¹' I k)
    rw [← Measure.map_apply hZ (hI_meas k), ← Measure.map_apply hX (hI_meas k), hXZ]
  have hTk : ∀ k : ℤ, ∃ T : Ω → ℝ,
      MeasurePreserving T (P.restrict (A k)) ((P.restrict (B k)).map Y) := by
    intro k
    have : IsAtomless (P.restrict (A k)) := IsAtomless.restrict (hA_m k)
    refine IsAtomless.exists_measurePreserving_of_measure_univ_eq (P.restrict (A k))
      ((P.restrict (B k)).map Y) ?_
    rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, hAB_meas k]
  choose T hT using hTk
  let W : Ω → ℝ := fun ω ↦ T (kOf (Z ω)) ω
  have hW_meas : Measurable W := by
    intro E hE
    have hpre : W ⁻¹' E = ⋃ k : ℤ, A k ∩ (T k) ⁻¹' E := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, A]
      constructor
      · intro hω
        refine ⟨kOf (Z ω), hI_mem (Z ω), ?_⟩
        exact hω
      · rintro ⟨k, hk, hTkE⟩
        have hkeq : kOf (Z ω) = k := (hI_eq (Z ω) k).mp hk
        simpa only [W, hkeq] using hTkE
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hA_m k).inter ((hT k).measurable hE)
  have hW_eq_on : ∀ k : ℤ, ∀ ω ∈ A k, W ω = T k ω := by
    intro k ω hω
    have hk : kOf (Z ω) = k := (hI_eq (Z ω) k).mp hω
    simp [W, hk]
  have hW_restrict_map : ∀ k : ℤ, (P.restrict (A k)).map W = (P.restrict (B k)).map Y := by
    intro k
    have hae : W =ᵐ[P.restrict (A k)] T k :=
      ae_restrict_of_forall_mem (hA_m k) (hW_eq_on k)
    rw [Measure.map_congr hae, (hT k).map_eq]
  have hW_map : P.map W = P.map Y := by
    ext E hE
    rw [Measure.map_apply hW_meas hE, Measure.map_apply hY hE]
    have h1 : P (W ⁻¹' E) = ∑' k : ℤ, P (A k ∩ W ⁻¹' E) := by
      have hset : W ⁻¹' E = ⋃ k : ℤ, A k ∩ W ⁻¹' E := by
        rw [← iUnion_inter, hA_uni, univ_inter]
      have hdisj : Pairwise fun i j ↦ Disjoint (A i ∩ W ⁻¹' E) (A j ∩ W ⁻¹' E) := fun i j hij ↦
        (hA_disj hij).mono inter_subset_left inter_subset_left
      conv_lhs => rw [hset]
      exact measure_iUnion hdisj fun k ↦ (hA_m k).inter (hW_meas hE)
    have h2 : P (Y ⁻¹' E) = ∑' k : ℤ, P (B k ∩ Y ⁻¹' E) := by
      have hset : Y ⁻¹' E = ⋃ k : ℤ, B k ∩ Y ⁻¹' E := by
        rw [← iUnion_inter, hB_uni, univ_inter]
      have hdisj : Pairwise fun i j ↦ Disjoint (B i ∩ Y ⁻¹' E) (B j ∩ Y ⁻¹' E) := fun i j hij ↦
        (hB_disj hij).mono inter_subset_left inter_subset_left
      conv_lhs => rw [hset]
      exact measure_iUnion hdisj fun k ↦ (hB_m k).inter (hY hE)
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    have hL : P (A k ∩ W ⁻¹' E) = ((P.restrict (A k)).map W) E := by
      rw [Measure.map_apply hW_meas hE, Measure.restrict_apply (hW_meas hE), inter_comm]
    have hR : P (B k ∩ Y ⁻¹' E) = ((P.restrict (B k)).map Y) E := by
      rw [Measure.map_apply hY hE, Measure.restrict_apply (hY hE), inter_comm]
    rw [hL, hR, hW_restrict_map k]
  have hW_int : Integrable W P := by
    have h1 : Integrable id (P.map Y) :=
      (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY_int
    rw [← hW_map] at h1
    exact (integrable_map_measure aestronglyMeasurable_id hW_meas.aemeasurable).mp h1
  let s : ℝ → ℝ := fun x ↦ (kOf x : ℝ) * δ
  have hs_meas : Measurable s := (measurable_from_top.comp hkOf_meas).mul_const δ
  have hs_err : ∀ x : ℝ, |x - s x| ≤ δ := by
    intro x
    have hx := hI_mem x
    have h0 : 0 ≤ x - s x := sub_nonneg.mpr hx.1
    have hlt : x - s x < δ := by dsimp only [s]; linarith [hx.2]
    rw [abs_of_nonneg h0]
    exact hlt.le
  have h_s_lintegral :
      ∫⁻ ω, ‖s (Z ω) * W ω‖ₑ ∂P = ∫⁻ ω, ‖s (X ω) * Y ω‖ₑ ∂P := by
    have hZW_m : Measurable (fun ω ↦ ‖s (Z ω) * W ω‖ₑ) :=
      ((hs_meas.comp hZ).mul hW_meas).eNorm
    have hXY_m : Measurable (fun ω ↦ ‖s (X ω) * Y ω‖ₑ) :=
      ((hs_meas.comp hX).mul hY).eNorm
    have hL : ∫⁻ ω, ‖s (Z ω) * W ω‖ₑ ∂P = ∑' k : ℤ, ∫⁻ ω in A k, ‖s (Z ω) * W ω‖ₑ ∂P := by
      rw [← setLIntegral_univ, ← hA_uni]
      exact lintegral_iUnion hA_m hA_disj fun ω ↦ ‖s (Z ω) * W ω‖ₑ
    have hR : ∫⁻ ω, ‖s (X ω) * Y ω‖ₑ ∂P = ∑' k : ℤ, ∫⁻ ω in B k, ‖s (X ω) * Y ω‖ₑ ∂P := by
      rw [← setLIntegral_univ, ← hB_uni]
      exact lintegral_iUnion hB_m hB_disj fun ω ↦ ‖s (X ω) * Y ω‖ₑ
    rw [hL, hR]
    refine tsum_congr fun k ↦ ?_
    have hAk_eq : (fun ω ↦ ‖s (Z ω) * W ω‖ₑ) =ᵐ[P.restrict (A k)]
        fun ω ↦ ‖(k : ℝ) * δ * W ω‖ₑ := by
      refine ae_restrict_of_forall_mem (hA_m k) fun ω hω ↦ ?_
      have hk : kOf (Z ω) = k := (hI_eq (Z ω) k).mp hω
      simp [s, hk]
    have hBk_eq : (fun ω ↦ ‖s (X ω) * Y ω‖ₑ) =ᵐ[P.restrict (B k)]
        fun ω ↦ ‖(k : ℝ) * δ * Y ω‖ₑ := by
      refine ae_restrict_of_forall_mem (hB_m k) fun ω hω ↦ ?_
      have hk : kOf (X ω) = k := (hI_eq (X ω) k).mp hω
      simp [s, hk]
    rw [lintegral_congr_ae hAk_eq, lintegral_congr_ae hBk_eq]
    have hm_const : Measurable (fun y : ℝ ↦ ‖(k : ℝ) * δ * y‖ₑ) :=
      (measurable_const.mul measurable_id).eNorm
    calc ∫⁻ ω, ‖(k : ℝ) * δ * W ω‖ₑ ∂(P.restrict (A k))
        = ∫⁻ y, ‖(k : ℝ) * δ * y‖ₑ ∂((P.restrict (A k)).map W) :=
          (lintegral_map hm_const hW_meas).symm
      _ = ∫⁻ y, ‖(k : ℝ) * δ * y‖ₑ ∂((P.restrict (B k)).map Y) := by rw [hW_restrict_map k]
      _ = ∫⁻ ω, ‖(k : ℝ) * δ * Y ω‖ₑ ∂(P.restrict (B k)) :=
          lintegral_map hm_const hY
  have hint_XY_iff_sXY :
      Integrable (fun ω ↦ X ω * Y ω) P ↔ Integrable (fun ω ↦ s (X ω) * Y ω) P := by
    have hdiff : Integrable (fun ω ↦ (X ω - s (X ω)) * Y ω) P := by
      refine (hY_int.norm.const_mul δ).mono'
        (((hX.sub (hs_meas.comp hX)).mul hY).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hs_err (X ω)) (abs_nonneg _)
    constructor
    · intro h
      exact (h.sub hdiff).congr (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
    · intro h
      exact (h.add hdiff).congr (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; ring)
  have hint_ZW_iff_sZW :
      Integrable (fun ω ↦ Z ω * W ω) P ↔ Integrable (fun ω ↦ s (Z ω) * W ω) P := by
    have hdiff : Integrable (fun ω ↦ (Z ω - s (Z ω)) * W ω) P := by
      refine (hW_int.norm.const_mul δ).mono'
        (((hZ.sub (hs_meas.comp hZ)).mul hW_meas).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hs_err (Z ω)) (abs_nonneg _)
    constructor
    · intro h
      exact (h.sub hdiff).congr (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
    · intro h
      exact (h.add hdiff).congr (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; ring)
  have hint_s_iff :
      Integrable (fun ω ↦ s (X ω) * Y ω) P ↔ Integrable (fun ω ↦ s (Z ω) * W ω) P := by
    simp only [Integrable, hasFiniteIntegral_iff_eNorm, h_s_lintegral]
    exact ⟨fun h ↦ ⟨((hs_meas.comp hZ).mul hW_meas).aestronglyMeasurable, h.2⟩,
      fun h ↦ ⟨((hs_meas.comp hX).mul hY).aestronglyMeasurable, h.2⟩⟩
  have hint_iff : Integrable (fun ω ↦ X ω * Y ω) P ↔ Integrable (fun ω ↦ Z ω * W ω) P :=
    hint_XY_iff_sXY.trans (hint_s_iff.trans hint_ZW_iff_sZW.symm)
  refine ⟨W, hW_meas, hW_map, hint_iff, ?_⟩
  by_cases hint : Integrable (fun ω ↦ X ω * Y ω) P
  · have hint_ZW : Integrable (fun ω ↦ Z ω * W ω) P := hint_iff.mp hint
    have hint_sXY : Integrable (fun ω ↦ s (X ω) * Y ω) P := hint_XY_iff_sXY.mp hint
    have hint_sZW : Integrable (fun ω ↦ s (Z ω) * W ω) P := hint_ZW_iff_sZW.mp hint_ZW
    have hs_int_eq : ∫ ω, s (Z ω) * W ω ∂P = ∫ ω, s (X ω) * Y ω ∂P := by
      have hL : ∫ ω, s (Z ω) * W ω ∂P = ∑' k : ℤ, ∫ ω in A k, s (Z ω) * W ω ∂P := by
        rw [← setIntegral_univ, ← hA_uni]
        exact integral_iUnion hA_m hA_disj (by rw [hA_uni]; exact hint_sZW.integrableOn)
      have hR : ∫ ω, s (X ω) * Y ω ∂P = ∑' k : ℤ, ∫ ω in B k, s (X ω) * Y ω ∂P := by
        rw [← setIntegral_univ, ← hB_uni]
        exact integral_iUnion hB_m hB_disj (by rw [hB_uni]; exact hint_sXY.integrableOn)
      rw [hL, hR]
      refine tsum_congr fun k ↦ ?_
      have hAk_eq : (fun ω ↦ s (Z ω) * W ω) =ᵐ[P.restrict (A k)] fun ω ↦ (k : ℝ) * δ * W ω := by
        refine ae_restrict_of_forall_mem (hA_m k) fun ω hω ↦ ?_
        have hk : kOf (Z ω) = k := (hI_eq (Z ω) k).mp hω
        simp [s, hk]
      have hBk_eq : (fun ω ↦ s (X ω) * Y ω) =ᵐ[P.restrict (B k)] fun ω ↦ (k : ℝ) * δ * Y ω := by
        refine ae_restrict_of_forall_mem (hB_m k) fun ω hω ↦ ?_
        have hk : kOf (X ω) = k := (hI_eq (X ω) k).mp hω
        simp [s, hk]
      rw [integral_congr_ae hAk_eq, integral_congr_ae hBk_eq, integral_const_mul,
        integral_const_mul]
      congr 1
      calc ∫ ω, W ω ∂(P.restrict (A k))
          = ∫ y, y ∂((P.restrict (A k)).map W) :=
            (integral_map hW_meas.aemeasurable aestronglyMeasurable_id).symm
        _ = ∫ y, y ∂((P.restrict (B k)).map Y) := by rw [hW_restrict_map k]
        _ = ∫ ω, Y ω ∂(P.restrict (B k)) :=
            integral_map hY.aemeasurable aestronglyMeasurable_id
    have hW_abs_int : ∫ ω, |W ω| ∂P = ∫ ω, |Y ω| ∂P := by
      have h1 : ∫ x, |x| ∂(P.map W) = ∫ ω, |W ω| ∂P :=
        integral_map hW_meas.aemeasurable continuous_abs.aestronglyMeasurable
      have h2 : ∫ x, |x| ∂(P.map Y) = ∫ ω, |Y ω| ∂P :=
        integral_map hY.aemeasurable continuous_abs.aestronglyMeasurable
      rw [← h1, hW_map, h2]
    have hdiff1 : |∫ ω, X ω * Y ω ∂P - ∫ ω, s (X ω) * Y ω ∂P| ≤ δ * ∫ ω, |Y ω| ∂P := by
      rw [← integral_sub hint hint_sXY]
      calc |∫ ω, (X ω * Y ω - s (X ω) * Y ω) ∂P|
          ≤ ∫ ω, |X ω * Y ω - s (X ω) * Y ω| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := P) (fun ω ↦ X ω * Y ω - s (X ω) * Y ω)
        _ ≤ ∫ ω, δ * |Y ω| ∂P := by
            refine integral_mono (hint.sub hint_sXY).abs (hY_int.abs.const_mul δ) fun ω ↦ ?_
            have h1 : X ω * Y ω - s (X ω) * Y ω = (X ω - s (X ω)) * Y ω := by ring
            rw [h1, abs_mul]
            exact mul_le_mul_of_nonneg_right (hs_err (X ω)) (abs_nonneg _)
        _ = δ * ∫ ω, |Y ω| ∂P := integral_const_mul _ _
    have hdiff2 : |∫ ω, Z ω * W ω ∂P - ∫ ω, s (Z ω) * W ω ∂P| ≤ δ * ∫ ω, |Y ω| ∂P := by
      rw [← integral_sub hint_ZW hint_sZW, ← hW_abs_int]
      calc |∫ ω, (Z ω * W ω - s (Z ω) * W ω) ∂P|
          ≤ ∫ ω, |Z ω * W ω - s (Z ω) * W ω| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := P) (fun ω ↦ Z ω * W ω - s (Z ω) * W ω)
        _ ≤ ∫ ω, δ * |W ω| ∂P := by
            refine integral_mono (hint_ZW.sub hint_sZW).abs (hW_int.abs.const_mul δ) fun ω ↦ ?_
            have h1 : Z ω * W ω - s (Z ω) * W ω = (Z ω - s (Z ω)) * W ω := by ring
            rw [h1, abs_mul]
            exact mul_le_mul_of_nonneg_right (hs_err (Z ω)) (abs_nonneg _)
        _ = δ * ∫ ω, |W ω| ∂P := integral_const_mul _ _
    calc |∫ ω, X ω * Y ω ∂P - ∫ ω, Z ω * W ω ∂P|
        ≤ |∫ ω, X ω * Y ω ∂P - ∫ ω, s (X ω) * Y ω ∂P| +
            |∫ ω, s (Z ω) * W ω ∂P - ∫ ω, Z ω * W ω ∂P| := by
          rw [hs_int_eq]; exact abs_sub_le _ _ _
      _ = |∫ ω, X ω * Y ω ∂P - ∫ ω, s (X ω) * Y ω ∂P| +
            |∫ ω, Z ω * W ω ∂P - ∫ ω, s (Z ω) * W ω ∂P| := by
          rw [abs_sub_comm (∫ ω, s (Z ω) * W ω ∂P)]
      _ ≤ δ * ∫ ω, |Y ω| ∂P + δ * ∫ ω, |Y ω| ∂P := add_le_add hdiff1 hdiff2
      _ = 2 * δ * ∫ ω, |Y ω| ∂P := by ring
  · have hnot_ZW : ¬ Integrable (fun ω ↦ Z ω * W ω) P := fun h ↦ hint (hint_iff.mpr h)
    rw [integral_undef hint, integral_undef hnot_ZW, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hδ.le) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- **Delbaen Section 1 (`line 220`)**: On an atomless probability space $(\Omega, \mathcal{F},
\mathbb{P})$, the coherent risk measure $\rho$ is law invariant if and only if its scenario set
$\mathcal{S}$ is closed under equimeasurable rearrangements. -/
theorem isLawInvariant_iff_isRearrangementClosed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ScenarioSet Ω P) [IsProbabilityMeasure P] [IsAtomless P] :
    S.IsLawInvariant ↔ S.IsRearrangementClosed := by
  constructor
  · intro hlaw
    rw [isRearrangementClosed_def]
    intro h g hh hh_m hg_m hmap
    by_contra hg_not
    have hg_int : Integrable g P := by
      have h1 : Integrable id (P.map h) :=
        (integrable_map_measure aestronglyMeasurable_id hh_m.aemeasurable).mpr (S.mem_L1 h hh)
      rw [← hmap] at h1
      exact (integrable_map_measure aestronglyMeasurable_id hg_m.aemeasurable).mp h1
    let K : Set (Lp ℝ 1 P) :=
      {x : Lp ℝ 1 P | ∃ (f : Ω → ℝ) (hf : f ∈ S.densities), x = (S.mem_L1 f hf).toL1 f}
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
      refine ⟨a • f₁ + b • f₂, S.convex hf₁ hf₂ ha hb hab, ?_⟩
      ext1
      filter_upwards [Lp.coeFn_add (a • (S.mem_L1 f₁ hf₁).toL1 f₁)
          (b • (S.mem_L1 f₂ hf₂).toL1 f₂),
        Lp.coeFn_smul a ((S.mem_L1 f₁ hf₁).toL1 f₁),
        Lp.coeFn_smul b ((S.mem_L1 f₂ hf₂).toL1 f₂),
        Integrable.coeFn_toL1 (S.mem_L1 f₁ hf₁),
        Integrable.coeFn_toL1 (S.mem_L1 f₂ hf₂),
        Integrable.coeFn_toL1 (S.mem_L1 (a • f₁ + b • f₂) (S.convex hf₁ hf₂ ha hb hab))]
        with ω hadd hsa hsb hf1 hf2 hsum
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsa hsb ⊢
      rw [hadd, hsa, hsb, hf1, hf2, hsum]
      simp
    have hK_closed : IsClosed K := by
      rw [← closure_eq_iff_isClosed]
      refine subset_antisymm ?_ subset_closure
      intro x hx
      rw [Metric.mem_closure_iff] at hx
      have hx_int : Integrable (x : Ω → ℝ) P := L1.integrable_coeFn x
      have hx_mem : (x : Ω → ℝ) ∈ S.densities := by
        refine S.closed_L1 (x : Ω → ℝ) hx_int fun ε hε ↦ ?_
        obtain ⟨y, ⟨f, hf, rfl⟩, hdist⟩ := hx ε hε
        refine ⟨f, hf, ?_⟩
        have hdist_eq : dist x ((S.mem_L1 f hf).toL1 f) = ∫ ω, |x ω - f ω| ∂P := by
          rw [dist_eq_norm, Lp.norm_def,
            eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          have hae : (fun ω ↦ ‖(x - (S.mem_L1 f hf).toL1 f : Lp ℝ 1 P) ω‖ₑ) =ᵐ[P]
              fun ω ↦ ENNReal.ofReal |x ω - f ω| := by
            filter_upwards [Lp.coeFn_sub x ((S.mem_L1 f hf).toL1 f),
              Integrable.coeFn_toL1 (S.mem_L1 f hf)] with ω hsub hfω
            rw [hsub, Pi.sub_apply, hfω, Real.eNorm_eq_ofReal_abs]
          have hint_abs : Integrable (fun ω ↦ |x ω - f ω|) P :=
            (hx_int.sub (S.mem_L1 f hf)).abs
          rw [lintegral_congr_ae hae,
            ← ofReal_integral_eq_lintegral_ofReal hint_abs
              (ae_of_all _ fun _ ↦ abs_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
        rwa [← hdist_eq]
      refine ⟨x, hx_mem, ?_⟩
      ext1
      exact (Integrable.coeFn_toL1 hx_int).symm
    let x_g : Lp ℝ 1 P := hg_int.toL1 g
    have hxg_not : x_g ∉ K := by
      rintro ⟨f, hf, heq⟩
      have hae : f =ᵐ[P] g := by
        have h1 : ((S.mem_L1 f hf).toL1 f : Ω → ℝ) =ᵐ[P] x_g := by rw [← heq]
        exact (Integrable.coeFn_toL1 (S.mem_L1 f hf)).symm.trans
          (h1.trans (Integrable.coeFn_toL1 hg_int))
      exact hg_not (S.mem_of_ae_eq hf hae)
    obtain ⟨φ, u, hφ_lt, hφ_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hxg_not
    let ψ_inf : Lp ℝ ⊤ P := (Lp.dualOneEquiv ℝ P).symm φ
    let ξ_raw : Ω → ℝ := fun ω ↦ -(ψ_inf ω)
    have hξ_memLp : MemLp ξ_raw ⊤ P := (Lp.memLp ψ_inf).neg
    let M : ℝ := (eLpNorm ξ_raw ⊤ P).toReal
    let ξ : Ω → ℝ := fun ω ↦ max (-M) (min M (hξ_memLp.aestronglyMeasurable.mk ξ_raw ω))
    have hξ_meas : Measurable ξ :=
      measurable_const.max
        (measurable_const.min hξ_memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    have hξ_bdd : ∀ ω, |ξ ω| ≤ M := fun ω ↦ by
      dsimp only [ξ]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [ENNReal.toReal_nonneg (a := eLpNorm ξ_raw ⊤ P)])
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
    have hpair : ∀ {f : Ω → ℝ} (hf_int : Integrable f P),
        ∫ ω, ξ ω * f ω ∂P = -φ (hf_int.toL1 f) := by
      intro f hf_int
      have h1 : (fun ω ↦ ξ ω * f ω) =ᵐ[P] fun ω ↦ -(ψ_inf ω * f ω) :=
        hξ_ae.mono fun ω hω ↦ by dsimp only; rw [← hω]; dsimp only [ξ_raw]; ring
      have h2 : (fun ω ↦ ψ_inf ω * f ω) =ᵐ[P] fun ω ↦ ψ_inf ω * hf_int.toL1 f ω :=
        (Integrable.coeFn_toL1 hf_int).mono fun ω hω ↦ by dsimp only; rw [hω]
      rw [integral_congr_ae h1, integral_neg, integral_congr_ae h2,
        MeasureTheory.Lp.integral_dualOneEquiv_symm_mul]
    have h_strict : -u < ∫ ω, ξ ω * g ω ∂P := by rw [hpair hg_int]; linarith
    have hf_upper : ∀ f ∈ S.densities, ∫ ω, ξ ω * f ω ∂P ≤ -u := by
      intro f hf
      rw [hpair (S.mem_L1 f hf)]
      have hmem_K : (S.mem_L1 f hf).toL1 f ∈ K := ⟨f, hf, rfl⟩
      linarith [hφ_gt _ hmem_K]
    have hrisk_le : S.risk ξ ≤ -u := by
      rw [risk_def]
      refine csSup_le (S.nonempty.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      exact hf_upper f hf
    let Δ : ℝ := ∫ ω, ξ ω * g ω ∂P - (-u)
    have hΔ_pos : 0 < Δ := sub_pos.mpr h_strict
    let M₀ : ℝ := max M 1
    have hM₀_pos : 0 < M₀ := by positivity
    have hξ_int : Integrable ξ P :=
      Integrable.of_bound hξ_meas.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hξ_bdd ω)
    obtain ⟨ξ', hξ'_meas, hξ'_map, _, happrox⟩ :=
      exists_measure_preserving_partition_approx hg_m hξ_meas hh_m hmap.symm hξ_int
        (δ := Δ / (4 * (M₀ + 1))) (by positivity)
    have hξ'_ae_bdd : ∀ᵐ ω ∂P, |ξ' ω| ≤ M := by
      have hpre : P {ω | |ξ' ω| ≤ M} = 1 := by
        have hset_eq : {ω | |ξ' ω| ≤ M} = ξ' ⁻¹' Icc (-M) M := by
          ext ω; simp [abs_le]
        have hset_eq0 : {ω | |ξ ω| ≤ M} = ξ ⁻¹' Icc (-M) M := by
          ext ω; simp [abs_le]
        have huniv : {ω | |ξ ω| ≤ M} = univ := eq_univ_iff_forall.mpr hξ_bdd
        rw [hset_eq, ← Measure.map_apply hξ'_meas measurableSet_Icc, hξ'_map,
          Measure.map_apply hξ_meas measurableSet_Icc, ← hset_eq0, huniv, measure_univ]
      rw [ae_iff]
      have hm : MeasurableSet {ω | |ξ' ω| ≤ M} := measurableSet_le hξ'_meas.norm measurable_const
      have hc := measure_add_measure_compl (μ := P) hm
      rw [measure_univ, hpre] at hc
      by_contra hne
      exact (ENNReal.lt_add_right ENNReal.one_ne_top hne).ne' hc
    have hbdd_ξ' : BddAbove ((fun f ↦ ∫ ω, ξ' ω * f ω ∂P) '' S.densities) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf_int := S.mem_L1 f hf
      have hprod_int : Integrable (fun ω ↦ ξ' ω * f ω) P := by
        refine (hf_int.norm.const_mul M).mono' (hξ'_meas.aestronglyMeasurable.mul hf_int.1) ?_
        filter_upwards [hξ'_ae_bdd] with ω hω
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
      calc ∫ ω, ξ' ω * f ω ∂P
          ≤ ∫ ω, |ξ' ω * f ω| ∂P := (le_abs_self _).trans abs_integral_le_integral_abs
        _ ≤ ∫ ω, M * |f ω| ∂P := by
            refine integral_mono_ae hprod_int.abs (hf_int.abs.const_mul M) ?_
            filter_upwards [hξ'_ae_bdd] with ω hω
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
        _ = M * ∫ ω, |f ω| ∂P := integral_const_mul _ _
        _ = M := by rw [S.integral_abs_eq_one hf, mul_one]
    have hrisk_ξ'_eq : S.risk ξ' = S.risk ξ := hlaw hξ'_meas hξ_meas hξ'_map
    have hint_ξ_le : ∫ ω, |ξ ω| ∂P ≤ M₀ := by
      calc ∫ ω, |ξ ω| ∂P ≤ ∫ _ : Ω, M₀ ∂P :=
            integral_mono hξ_int.abs (integrable_const M₀) fun ω ↦
              (hξ_bdd ω).trans (le_max_left M 1)
        _ = M₀ := by simp
    have hdiff_lt : |∫ ω, g ω * ξ ω ∂P - ∫ ω, h ω * ξ' ω ∂P| < Δ := by
      have h2 : 2 * (Δ / (4 * (M₀ + 1))) * ∫ ω, |ξ ω| ∂P ≤
          2 * (Δ / (4 * (M₀ + 1))) * M₀ :=
        mul_le_mul_of_nonneg_left hint_ξ_le (by positivity)
      have h3 : 2 * (Δ / (4 * (M₀ + 1))) * M₀ < Δ := by
        have : M₀ / (M₀ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hstep : 2 * (Δ / (4 * (M₀ + 1))) * M₀ = (Δ / 2) * (M₀ / (M₀ + 1)) := by
          field_simp; ring
        rw [hstep]
        calc (Δ / 2) * (M₀ / (M₀ + 1)) < (Δ / 2) * 1 := mul_lt_mul_of_pos_left this (by positivity)
          _ < Δ := by linarith
      exact (happrox.trans h2).trans_lt h3
    have hcomm1 : ∫ ω, g ω * ξ ω ∂P = ∫ ω, ξ ω * g ω ∂P := by congr 1 with ω; ring
    have hcomm2 : ∫ ω, h ω * ξ' ω ∂P = ∫ ω, ξ' ω * h ω ∂P := by congr 1 with ω; ring
    rw [hcomm1, hcomm2] at hdiff_lt
    have hge_risk : ∫ ω, ξ' ω * h ω ∂P ≤ S.risk ξ' := by
      rw [risk_def]
      exact le_csSup hbdd_ξ' ⟨h, hh, rfl⟩
    have hlt_abs := (abs_lt.mp hdiff_lt).2
    linarith
  · intro hrearr η η' hη hη' hmap
    rw [isRearrangementClosed_def] at hrearr
    have happrox_side : ∀ {X Z : Ω → ℝ} (hX : Measurable X) (hZ : Measurable Z)
        (hXZ : P.map X = P.map Z),
        ∀ h ∈ S.densities, ∀ ε : ℝ, 0 < ε →
          ∃ g ∈ S.densities, |∫ ω, X ω * h ω ∂P - ∫ ω, Z ω * g ω ∂P| < ε := by
      intro X Z hX hZ hXZ h hh ε hε
      let h_m : Ω → ℝ := (S.mem_L1 h hh).1.mk h
      have hh_m : Measurable h_m := (S.mem_L1 h hh).1.stronglyMeasurable_mk.measurable
      have hae_h : h =ᵐ[P] h_m := (S.mem_L1 h hh).1.ae_eq_mk
      have hhm_mem : h_m ∈ S.densities := S.mem_of_ae_eq hh hae_h
      have hhm_int : Integrable h_m P := S.mem_L1 h_m hhm_mem
      obtain ⟨g, hg_meas, hg_map, _, happrox⟩ :=
        exists_measure_preserving_partition_approx hX hh_m hZ hXZ.symm hhm_int
          (δ := ε / 3) (by positivity)
      refine ⟨g, hrearr hhm_mem hh_m hg_meas hg_map, ?_⟩
      have heq_int : ∫ ω, X ω * h ω ∂P = ∫ ω, X ω * h_m ω ∂P := by
        have hae_mul : (fun ω ↦ X ω * h ω) =ᵐ[P] fun ω ↦ X ω * h_m ω :=
          hae_h.mono fun ω hω ↦ by dsimp only; rw [hω]
        exact integral_congr_ae hae_mul
      rw [S.integral_abs_eq_one hhm_mem, mul_one] at happrox
      rw [heq_int]
      linarith
    have hbdd_iff :
        BddAbove ((fun h ↦ ∫ ω, η ω * h ω ∂P) '' S.densities) ↔
          BddAbove ((fun h ↦ ∫ ω, η' ω * h ω ∂P) '' S.densities) := by
      constructor
      · rintro ⟨B, hB⟩
        refine ⟨B + 1, ?_⟩
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨h, hh, hlt⟩ := happrox_side hη' hη hmap.symm g hg 1 zero_lt_one
        have hle := hB ⟨h, hh, rfl⟩
        linarith [(abs_lt.mp hlt).2]
      · rintro ⟨B, hB⟩
        refine ⟨B + 1, ?_⟩
        rintro _ ⟨h, hh, rfl⟩
        obtain ⟨g, hg, hlt⟩ := happrox_side hη hη' hmap h hh 1 zero_lt_one
        have hle := hB ⟨g, hg, rfl⟩
        linarith [(abs_lt.mp hlt).2]
    rw [risk_def, risk_def]
    by_cases hbdd : BddAbove ((fun h ↦ ∫ ω, η ω * h ω ∂P) '' S.densities)
    · have hbdd' : BddAbove ((fun h ↦ ∫ ω, η' ω * h ω ∂P) '' S.densities) := hbdd_iff.mp hbdd
      refine le_antisymm ?_ ?_
      · refine csSup_le (S.nonempty.image _) ?_
        rintro _ ⟨h, hh, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨g, hg, hlt⟩ := happrox_side hη hη' hmap h hh ε hε
        have hle := le_csSup hbdd' ⟨g, hg, rfl⟩
        linarith [(abs_lt.mp hlt).2]
      · refine csSup_le (S.nonempty.image _) ?_
        rintro _ ⟨g, hg, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨h, hh, hlt⟩ := happrox_side hη' hη hmap.symm g hg ε hε
        have hle := le_csSup hbdd ⟨h, hh, rfl⟩
        linarith [(abs_lt.mp hlt).2]
    · have hbdd' : ¬ BddAbove ((fun h ↦ ∫ ω, η' ω * h ω ∂P) '' S.densities) :=
        fun h ↦ hbdd (hbdd_iff.mpr h)
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd']

end ScenarioSet

end Papers.arxiv_2109_10612
