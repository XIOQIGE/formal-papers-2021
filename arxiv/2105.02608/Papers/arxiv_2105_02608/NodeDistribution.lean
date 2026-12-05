module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Gharib, Fatemeh Afghah, "How UAVs'
   Highly Dynamic 3D Movement Improves Network Security?", arXiv:2105.02608,
   https://arxiv.org/abs/2105.02608. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.CentralLimitTheorem
public import Papers.arxiv_2105_02608.CommunicationDensity

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Lemma 3.1 (`lem::nodeDistribution`): Disproofs and Asymptotic CLT Repairs

This module formalizes Lemma 3.1 (`lem::nodeDistribution`, `main.tex:173-180`) of
`arXiv:2105.02608` and its mathematical discrepancies:

1. **Disproof of literal finite-`n` exact normality (`main.tex:173-176`)**: For any finite number
   of nodes `n ≥ 1`, neither the local node count/density in a communication region `B` (for any
   i.i.d. mobility law with `0 < P(X₀ ∈ B) < 1`) nor the sample mean of bounded non-degenerate
   i.i.d. node coordinates follows an exact Normal distribution `gaussianReal μ v`.
2. **Disproof of the proof's variance claim `σ² = σ_δ²` (`main.tex:179`)**: For `n ≥ 2` i.i.d.
   `L²` random variables with nonzero variance, `Var[sampleMean X n; P] = Var[X 0; P] / n ≠
   Var[X 0; P]`.
3. **Sharp asymptotic CLT repairs**:
   * `lem_nodeDistribution_density_clt`: For **any** i.i.d. 3D mobility distribution (requiring no
     moment hypothesis on positions), the centered and `√n`-rescaled empirical node density in any
     measurable region `B` (such as a communication sphere) converges in distribution to a Normal
     distribution whose mean and variance depend on the mobility law via `p = P(X₀ ∈ B)`.
   * `lem_nodeDistribution_proj_clt` and `lem_nodeDistribution_coord_clt`: Following the proof's
     3D position-vector setup `Xᵢ = (Xᵢ, Yᵢ, Zᵢ)`, for any i.i.d. `L²` 3D mobility law, every
     linear projection `⟪u, ·⟫` (and each coordinate `X, Y, Z`) satisfies the CLT.
4. **Unconditional concrete 3D witness (`counterexample_and_witness_lem_nodeDistribution`)**: A
   concrete infinite i.i.d. 3D UAV model inside `[0, 1]³` simultaneously witnessing all finite-`n`
   refutations (including `n = 100`, matching Table 1) and the non-degenerate asymptotic CLT.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Real ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2105_02608

/-- Sample mean `(1 / n) ∑_{i < n} Xᵢ` of the first `n` real-valued random variables
(`main.tex:179`). -/
@[expose]
noncomputable def sampleMean {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω

/-- Local spatial node density `(1 / V) ∑_{i < n} 𝟏_{Xᵢ ∈ B}` in a region `B` of volume `V`. -/
@[expose]
noncomputable def spatialRegionDensity {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (B : Set α)
    (V : ℝ) (ω : Ω) : ℝ :=
  nodeCountInRegion X n B ω / V

/-! ### Exact Finite-`n` Mean and Variance Identities -/

/-- Exact expectation of the sample mean of `n ≥ 1` identically distributed integrable random
variables: `𝔼[sampleMean X n] = 𝔼[X₀]` (`main.tex:179`). -/
theorem integral_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, sampleMean X n ω ∂P = ∫ ω, X 0 ω ∂P := by
  simp only [sampleMean]
  rw [integral_const_mul, integral_finsetSum]
  · have hterm : ∀ i ∈ Finset.range n, ∫ ω, X i ω ∂P = ∫ ω, X 0 ω ∂P :=
      fun i _ ↦ (hident i).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn']
  · intro i _
    exact (hident i).integrable_iff.mpr hint

/-- Exact variance of the sum of `n` i.i.d. `L²` random variables: `Var[∑_{i < n} Xᵢ] = n Var[X₀]`.
-/
theorem variance_sum_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) (n : ℕ) :
    Var[fun ω ↦ ∑ i ∈ Finset.range n, X i ω; P] = (n : ℝ) * Var[X 0; P] := by
  have hmem : ∀ i ∈ Finset.range n, MemLp (X i) 2 P :=
    fun i _ ↦ (hident i).memLp_iff.mpr hX
  rw [variance_fun_sum' hmem]
  have hdiag : ∀ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, cov[X i, X j; P] = Var[X 0; P] := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hmem i hi).aemeasurable, (hident i).variance_eq]
    · intro j hj hji
      exact (hindep.indepFun hji.symm).covariance_eq_zero (hmem i hi) (hmem j hj)
    · intro hni
      exact absurd hi hni
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact variance of the sample mean of `n ≥ 1` i.i.d. `L²` random variables:
`Var[sampleMean X n] = Var[X₀] / n`. -/
theorem variance_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) {n : ℕ} (hn : n ≠ 0) :
    Var[sampleMean X n; P] = Var[X 0; P] / (n : ℝ) := by
  change Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω; P] = Var[X 0; P] / (n : ℝ)
  rw [variance_const_mul, variance_sum_iid hindep hident hX n]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']

/-- **Refutation of the variance identity `σ² = σ_δ²` at `main.tex:179`**: for any `n ≥ 2` i.i.d.
`L²` random variables with nonzero variance, the sample mean variance `Var[X₀] / n` strictly
differs from `Var[X₀]`. -/
theorem variance_sampleMean_ne_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hvar : Var[X 0; P] ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    Var[sampleMean X n; P] ≠ Var[X 0; P] := by
  have hn0 : n ≠ 0 := by omega
  rw [variance_sampleMean hindep hident hX hn0]
  intro heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Var[X 0; P] = Var[X 0; P] * (n : ℝ) := (div_eq_iff hn_pos.ne').mp heq
  have hn1 : (n : ℝ) = 1 := by
    have : Var[X 0; P] * ((n : ℝ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with hv | hsub
    · exact absurd hv hvar
    · linarith
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma memLp_indicator_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} (hX : AEMeasurable X P)
    {B : Set α} (hB : MeasurableSet B) :
    MemLp (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X ω)) 2 P := by
  refine MemLp.of_bound ?_ 1 ?_
  · exact ((measurable_const.indicator hB).comp_aemeasurable hX).aestronglyMeasurable
  · refine ae_of_all _ fun ω ↦ ?_
    by_cases h : X ω ∈ B <;> simp [h]

private lemma integral_indicator_comp_real {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → α} (hX : AEMeasurable X P)
    {B : Set α} (hB : MeasurableSet B) :
    ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P = P.real (X ⁻¹' B) := by
  have hm : AEStronglyMeasurable (B.indicator (1 : α → ℝ)) (P.map X) :=
    (measurable_const.indicator hB).aestronglyMeasurable
  change ∫ ω, B.indicator (1 : α → ℝ) (X ω) ∂P = P.real (X ⁻¹' B)
  rw [← integral_map hX hm, MeasureTheory.integral_indicator_one hB, Measure.real,
    Measure.map_apply_of_aemeasurable hX hB, Measure.real]

/-- Exact Bernoulli variance of a single node's region indicator `𝟏_{X₀ ∈ B}`:
`Var[𝟏_{X₀ ∈ B}] = p (1 - p)` where `p = P(X₀ ∈ B)`. -/
theorem variance_indicator_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X0 : Ω → α} (hX0 : AEMeasurable X0 P)
    {B : Set α} (hB : MeasurableSet B) :
    Var[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X0 ω); P] =
      P.real (X0 ⁻¹' B) * (1 - P.real (X0 ⁻¹' B)) := by
  let I : Ω → ℝ := fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X0 ω)
  have hmem : MemLp I 2 P := memLp_indicator_comp hX0 hB
  have hsq : I ^ 2 = I := by
    ext ω
    by_cases h : X0 ω ∈ B <;> simp [I, h]
  have hint : ∫ ω, I ω ∂P = P.real (X0 ⁻¹' B) := integral_indicator_comp_real hX0 hB
  rw [variance_eq_sub hmem, hsq, hint]
  ring

/-- Exact variance of the node count in region `B` for `n` i.i.d. nodes:
`Var[Nₙ(B)] = n p (1 - p)`. -/
theorem variance_nodeCountInRegion {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set α} (hB : MeasurableSet B) (n : ℕ) :
    Var[nodeCountInRegion X n B; P] =
      (n : ℝ) * (P.real (X 0 ⁻¹' B) * (1 - P.real (X 0 ⁻¹' B))) := by
  let I : ℕ → Ω → ℝ := fun k ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X k ω)
  have hindep_I : iIndepFun I P :=
    hindep.comp (fun _ x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x)
      (fun _ ↦ measurable_const.indicator hB)
  have hident_I : ∀ i, IdentDistrib (I i) (I 0) P P :=
    fun i ↦ (hident i).comp (measurable_const.indicator hB)
  have hmem_I : MemLp (I 0) 2 P := memLp_indicator_comp (hident 0).aemeasurable_fst hB
  change Var[fun ω ↦ ∑ i ∈ Finset.range n, I i ω; P] = _
  rw [variance_sum_iid hindep_I hident_I hmem_I n,
    variance_indicator_comp (hident 0).aemeasurable_fst hB]

/-- Exact variance of the local spatial node density `Nₙ(B) / V` for `n` i.i.d. nodes:
`Var[Nₙ(B) / V] = n p (1 - p) / V²`. -/
theorem variance_spatialRegionDensity {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set α} (hB : MeasurableSet B) {V : ℝ} (hV : V ≠ 0) (n : ℕ) :
    Var[spatialRegionDensity X n B V; P] =
      (n : ℝ) * (P.real (X 0 ⁻¹' B) * (1 - P.real (X 0 ⁻¹' B))) / V ^ 2 := by
  have hfun : spatialRegionDensity X n B V = fun ω ↦ V⁻¹ * nodeCountInRegion X n B ω := by
    ext ω
    simp [spatialRegionDensity, div_eq_inv_mul]
  rw [hfun, variance_const_mul, variance_nodeCountInRegion hindep hident hB n]
  field_simp [hV]

/-! ### Disproofs of Literal Finite-`n` Exact Normality (`lem::nodeDistribution`) -/

/-- General non-normality criterion: no a.e.-bounded-above real random variable with nonzero
variance can follow any Normal distribution `gaussianReal μ v`. -/
theorem not_hasLaw_gaussianReal_of_ae_le_of_variance_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    {M : ℝ} (hle : ∀ᵐ ω ∂P, Z ω ≤ M) (hvar : Var[Z; P] ≠ 0)
    (μ : ℝ) (v : ℝ≥0) : ¬ HasLaw Z (gaussianReal μ v) P := by
  intro hLaw
  by_cases hv : v = 0
  · have hv0 : Var[Z; P] = 0 := by
      rw [← variance_id_map hLaw.aemeasurable, hLaw.map_eq, hv, gaussianReal_zero_var,
        variance_dirac]
    exact hvar hv0
  · have hvol_ne : volume (Set.Ioi M) ≠ 0 := by
      rw [Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    have hgauss_ne : gaussianReal μ v (Set.Ioi M) ≠ 0 :=
      fun h0 ↦ hvol_ne (gaussianReal_absolutelyContinuous' μ hv h0)
    have hmap_zero : (P.map Z) (Set.Ioi M) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Ioi]
      have hset : Z ⁻¹' Set.Ioi M = {ω | ¬ Z ω ≤ M} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, not_le]
      rw [hset]
      exact ae_iff.mp hle
    rw [hLaw.map_eq] at hmap_zero
    exact hgauss_ne hmap_zero

/-- **Disproof of literal finite-`n` normality for node counts (`lem::nodeDistribution`,
`main.tex:173-176`)**: for any `n ≥ 1` i.i.d. nodes and any measurable region `B` with
`0 < P(X₀ ∈ B) < 1`, the snapshot node count in `B` NEVER follows `gaussianReal μ v`. -/
theorem not_hasLaw_gaussianReal_nodeCountInRegion {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set α} (hB : MeasurableSet B)
    (hp0 : 0 < P.real (X 0 ⁻¹' B)) (hp1 : P.real (X 0 ⁻¹' B) < 1)
    {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (v : ℝ≥0) :
    ¬ HasLaw (nodeCountInRegion X n B) (gaussianReal μ v) P := by
  refine not_hasLaw_gaussianReal_of_ae_le_of_variance_ne_zero (M := (n : ℝ)) ?_ ?_ μ v
  · exact ae_of_all _ fun ω ↦ nodeCountInRegion_le X n B ω
  · rw [variance_nodeCountInRegion hindep hident hB n]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1p : 0 < 1 - P.real (X 0 ⁻¹' B) := sub_pos.mpr hp1
    exact (mul_pos hn' (mul_pos hp0 h1p)).ne'

/-- **Disproof of literal finite-`n` normality for local spatial node density
(`lem::nodeDistribution`, `main.tex:173-176`)**: for any `n ≥ 1`, any `V > 0`, and any measurable
region `B` with `0 < P(X₀ ∈ B) < 1`, the spatial node density `Nₙ(B) / V` NEVER follows
`gaussianReal μ v`. -/
theorem not_hasLaw_gaussianReal_spatialRegionDensity {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {B : Set α} (hB : MeasurableSet B)
    (hp0 : 0 < P.real (X 0 ⁻¹' B)) (hp1 : P.real (X 0 ⁻¹' B) < 1)
    {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) (v : ℝ≥0) :
    ¬ HasLaw (spatialRegionDensity X n B V) (gaussianReal μ v) P := by
  refine not_hasLaw_gaussianReal_of_ae_le_of_variance_ne_zero (M := (n : ℝ) / V) ?_ ?_ μ v
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [spatialRegionDensity]
    exact div_le_div_of_nonneg_right (nodeCountInRegion_le X n B ω) hV.le
  · rw [variance_spatialRegionDensity hindep hident hB hV.ne' n]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1p : 0 < 1 - P.real (X 0 ⁻¹' B) := sub_pos.mpr hp1
    exact (div_pos (mul_pos hn' (mul_pos hp0 h1p)) (pow_pos hV 2)).ne'

/-- **Disproof of literal finite-`n` normality for bounded sample means (`main.tex:179`)**: for
any `n ≥ 1` i.i.d. bounded non-degenerate node coordinates (such as any mobility model in a
bounded deployment region `[0, X] × [0, Y] × [0, Z]`), the finite-`n` sample mean NEVER follows
`gaussianReal μ v`. -/
theorem not_hasLaw_gaussianReal_sampleMean_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : MemLp (X 0) 2 P) (hvar : Var[X 0; P] ≠ 0)
    {M : ℝ} (hle : ∀ᵐ ω ∂P, X 0 ω ≤ M) {n : ℕ} (hn : 1 ≤ n)
    (μ : ℝ) (v : ℝ≥0) : ¬ HasLaw (sampleMean X n) (gaussianReal μ v) P := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ≤ M := by
    rw [ae_all_iff]
    intro i
    have h0_zero : P (X 0 ⁻¹' Set.Ioi M) = 0 := by
      have hset : X 0 ⁻¹' Set.Ioi M = {ω | ¬ X 0 ω ≤ M} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, not_le]
      rw [hset]
      exact ae_iff.mp hle
    have hi_zero : P (X i ⁻¹' Set.Ioi M) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hident i).aemeasurable_fst measurableSet_Ioi,
        (hident i).map_eq,
        Measure.map_apply_of_aemeasurable (hident 0).aemeasurable_fst measurableSet_Ioi]
      exact h0_zero
    rw [ae_iff]
    have hset : {ω | ¬ X i ω ≤ M} = X i ⁻¹' Set.Ioi M := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, not_le]
    rw [hset]
    exact hi_zero
  refine not_hasLaw_gaussianReal_of_ae_le_of_variance_ne_zero (M := M) ?_ ?_ μ v
  · filter_upwards [hall] with ω hω
    simp only [sampleMean]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω
        ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, M := by
          gcongr with i _
          exact hω i
      _ = M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  · rw [variance_sampleMean hindep hident hX (by omega)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_ne_zero hvar hn_pos.ne'

/-! ### Sharp Repaired Lemma 3.1 (Asymptotic Central Limit Theorems) -/

/-- **Repaired Lemma 3.1 (Empirical 3D Node-Density CLT, `lem::nodeDistribution`,
`main.tex:173-180`)**: for **any** i.i.d. 3D node mobility distribution (requiring no moment
hypotheses on positions), any measurable region `B ⊆ ℝ³` (in particular, any communication sphere
`Metric.ball c r`), and any positive normalization volume `V > 0`, the centered and
`√n`-rescaled local node density converges in distribution as `n → ∞` to the Normal law
`gaussianReal 0 (p (1 - p) / V²)` where `p = P(X₀ ∈ B)` depends on the mobility model. -/
theorem lem_nodeDistribution_density_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {Y : Ω' → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : MeasurableSet B) {V : ℝ} (hV : 0 < V)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : HasLaw Y
      (gaussianReal 0 ((P.real (X 0 ⁻¹' B) * (1 - P.real (X 0 ⁻¹' B))) / V ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ * (spatialRegionDensity X n B V ω - (n : ℝ) * (P.real (X 0 ⁻¹' B) / V)))
      atTop Y (fun _ ↦ P) P' := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X k ω) / V
  have hmeas_step : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      B.indicator (fun _ ↦ (1 : ℝ)) x / V) :=
    (measurable_const.indicator hB).div_const V
  have hindep_Z : iIndepFun Z P := hindep.comp (fun _ x ↦ B.indicator (fun _ ↦ (1 : ℝ)) x / V)
    (fun _ ↦ hmeas_step)
  have hident_Z : ∀ i, IdentDistrib (Z i) (Z 0) P P :=
    fun i ↦ (hident i).comp hmeas_step
  have hmem_Z : MemLp (Z 0) 2 P := by
    have h0 := memLp_indicator_comp (hident 0).aemeasurable_fst hB
    simpa [Z, div_eq_inv_mul] using h0.const_mul V⁻¹
  have hint_Z : ∫ ω, Z 0 ω ∂P = P.real (X 0 ⁻¹' B) / V := by
    simp only [Z]
    rw [integral_div, integral_indicator_comp_real (hident 0).aemeasurable_fst hB]
  have hvar_Z : Var[Z 0; P] = P.real (X 0 ⁻¹' B) * (1 - P.real (X 0 ⁻¹' B)) / V ^ 2 := by
    have hfun : Z 0 = fun ω ↦ V⁻¹ * B.indicator (fun _ ↦ (1 : ℝ)) (X 0 ω) := by
      ext ω; simp [Z, div_eq_inv_mul]
    rw [hfun, variance_const_mul, variance_indicator_comp (hident 0).aemeasurable_fst hB]
    field_simp [hV.ne']
  have hY' : HasLaw Y (gaussianReal 0 Var[Z 0; P].toNNReal) P' := by
    rwa [hvar_Z]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY' hmem_Z hindep_Z hident_Z
  have hsum : ∀ n ω, ∑ k ∈ Finset.range n, Z k ω = spatialRegionDensity X n B V ω := by
    intro n ω
    exact (nodeCountInRegion_div_eq_sum X n B V ω).symm
  simpa only [hsum, hint_Z] using hclt

/-- **Repaired Lemma 3.1 (3D Linear-Projection Sample-Mean CLT, `main.tex:179`)**: following the
proof's 3D vector model `Xᵢ = (Xᵢ, Yᵢ, Zᵢ)`, for any i.i.d. `L²` sequence of 3D node positions and
any direction `u ∈ ℝ³`, the standardized sample mean of `⟪u, Xᵢ⟫` converges in distribution as
`n → ∞` to `gaussianReal 0 Var[⟪u, X₀⟫]`. -/
theorem lem_nodeDistribution_proj_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {Y : Ω' → ℝ} (u : EuclideanSpace ℝ (Fin 3))
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : HasLaw Y (gaussianReal 0 Var[fun ω ↦ ⟪u, X 0 ω⟫; P].toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, ⟪u, X k ω⟫ - (n : ℝ) * ∫ ω', ⟪u, X 0 ω'⟫ ∂P))
      atTop Y (fun _ ↦ P) P' := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ u
  have hmeas_L : Measurable L := L.continuous.measurable
  have hmem_L : MemLp (fun ω ↦ ⟪u, X 0 ω⟫) 2 P :=
    (hX.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ L.le_opNorm (X 0 ω))
  have hindep_L : iIndepFun (fun k ω ↦ ⟪u, X k ω⟫) P :=
    hindep.comp (fun _ v ↦ L v) (fun _ ↦ hmeas_L)
  have hident_L : ∀ i, IdentDistrib (fun ω ↦ ⟪u, X i ω⟫) (fun ω ↦ ⟪u, X 0 ω⟫) P P :=
    fun i ↦ (hident i).comp hmeas_L
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub hY hmem_L hindep_L hident_L

/-- **Repaired Lemma 3.1 (3D Coordinate-wise Sample-Mean CLT, `main.tex:179`)**: for each spatial
coordinate `j : Fin 3` (`X`, `Y`, `Z`) of an i.i.d. `L²` 3D mobility model, the centered and
`√n`-rescaled coordinate sum converges in distribution to `gaussianReal 0 Var[X₀ⱼ]`. -/
theorem lem_nodeDistribution_coord_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {Y : Ω' → ℝ} (j : Fin 3)
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : HasLaw Y (gaussianReal 0 Var[fun ω ↦ X 0 ω j; P].toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, X k ω j - (n : ℝ) * ∫ ω', X 0 ω' j ∂P))
      atTop Y (fun _ ↦ P) P' := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j 1
  have hproj : ∀ (k : ℕ) (ω : Ω), ⟪u, X k ω⟫ = X k ω j := by
    intro k ω
    simp [u, EuclideanSpace.inner_single_left]
  have hY' : HasLaw Y (gaussianReal 0 Var[fun ω ↦ ⟪u, X 0 ω⟫; P].toNNReal) P' := by
    simpa only [hproj] using hY
  simpa only [hproj] using lem_nodeDistribution_proj_clt u hX hindep hident hY'

/-! ### Unconditional Concrete 3D Witness & Counterexample -/

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairBool : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp only [fairBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [ENNReal.add_halves]

private noncomputable def twoCornerPos (b : Bool) : EuclideanSpace ℝ (Fin 3) :=
  if b then (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1] else 0

/-- **Unconditional concrete 3D witness and counterexample for Lemma 3.1**: on an explicit i.i.d.
sequence of UAV positions inside `[0, 1]³ ⊆ ℝ³` (with `B = Metric.ball 0 (1 / 2)`):
1. All standing i.i.d. and `L²` hypotheses hold with `P(X₀ ∈ B) = 1 / 2` and `Var[X₀,₀] = 1 / 4`.
2. For **every** finite `n ≥ 1` (e.g., `n = 100`), neither the node count `Nₙ(B)`, nor the spatial
   density `Nₙ(B) / commVolume3D (1 / 2)`, nor the coordinate sample mean follows any Normal law
   `gaussianReal μ v` (disproving literal finite-`n` Lemma 3.1, `main.tex:173-176`).
3. For **every** `n ≥ 2`, `Var[sampleMean] = (1 / 4) / n ≠ 1 / 4 = Var[X₀,₀]` (disproving
   `σ² = σ_δ²` at `main.tex:179`).
4. As `n → ∞`, both the empirical node-density CLT and the coordinate sample-mean CLT hold with
   strictly positive limiting variance (`1 / 4 > 0`). -/
theorem counterexample_and_witness_lem_nodeDistribution :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin 3)),
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      MemLp (X 0) 2 P ∧
      P.real (X 0 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) = 1 / 2 ∧
      Var[fun ω ↦ X 0 ω 0; P] = 1 / 4 ∧
      (∀ n ≥ 1, ∀ (μ : ℝ) (v : ℝ≥0),
        ¬ HasLaw (nodeCountInRegion X n (Metric.ball 0 (1 / 2))) (gaussianReal μ v) P ∧
        ¬ HasLaw (spatialRegionDensity X n (Metric.ball 0 (1 / 2)) (commVolume3D (1 / 2)))
            (gaussianReal μ v) P ∧
        ¬ HasLaw (sampleMean (fun i ω ↦ X i ω 0) n) (gaussianReal μ v) P) ∧
      (∀ n ≥ 2, Var[sampleMean (fun i ω ↦ X i ω 0) n; P] ≠ Var[fun ω ↦ X 0 ω 0; P]) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω 0 - (n : ℝ) * (1 / 2)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (1 / 4 : ℝ≥0)) := by
  have hprob0 : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
  let X : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 3) := fun i ω ↦ twoCornerPos (ω i)
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 2)
  have hmeas_pos : Measurable twoCornerPos := measurable_of_countable twoCornerPos
  have hindep : iIndepFun X P := iIndepFun_infinitePi (fun _ ↦ hmeas_pos)
  have hmap_eval : ∀ i, P.map (fun ω : ℕ → Bool ↦ ω i) = fairBoolMeasure :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ ↦ fairBoolMeasure) i
  have hmap_X : ∀ i, P.map (X i) = fairBoolMeasure.map twoCornerPos := by
    intro i
    change P.map (twoCornerPos ∘ fun ω : ℕ → Bool ↦ ω i) = _
    rw [← Measure.map_map hmeas_pos (measurable_pi_apply i), hmap_eval i]
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := by
    intro i
    refine ⟨(hmeas_pos.comp (measurable_pi_apply i)).aemeasurable,
      (hmeas_pos.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    rw [hmap_X i, hmap_X 0]
  have hmemLp_X0 : MemLp (X 0) 2 P := by
    refine MemLp.of_bound
      ((hmeas_pos.comp (measurable_pi_apply 0)).aestronglyMeasurable) (√3) ?_
    refine ae_of_all _ fun ω ↦ ?_
    cases h : ω 0
    · simp only [X, twoCornerPos, h, Bool.false_eq_true, ↓reduceIte, norm_zero]
      positivity
    · simp only [X, twoCornerPos, h, ↓reduceIte]
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
      norm_num
  have hmem_B_false : twoCornerPos false ∈ B := by
    simp only [B, twoCornerPos, Bool.false_eq_true, ↓reduceIte, Metric.mem_ball, dist_self]
    norm_num
  have hmem_B_true : twoCornerPos true ∉ B := by
    simp only [B, twoCornerPos, ↓reduceIte, Metric.mem_ball, dist_zero_right, not_lt]
    rw [EuclideanSpace.norm_eq]
    have hnorm : ∑ i : Fin 3, ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1]) i‖ ^ 2 = 3 := by
      simp [Fin.sum_univ_three]
      norm_num
    rw [hnorm]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpre_B : twoCornerPos ⁻¹' B = {false} := by
    ext b
    cases b <;> simp [hmem_B_false, hmem_B_true]
  have hp_eq : P.real (X 0 ⁻¹' B) = 1 / 2 := by
    have hm0 : Measurable (X 0) := hmeas_pos.comp (measurable_pi_apply 0)
    have h1 : P (X 0 ⁻¹' B) = (P.map (X 0)) B :=
      (Measure.map_apply hm0 Metric.isOpen_ball.measurableSet).symm
    rw [Measure.real, h1, hmap_X 0,
      Measure.map_apply hmeas_pos Metric.isOpen_ball.measurableSet, hpre_B]
    simp only [fairBoolMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton false)]
    norm_num
  have hcoord_eval : ∀ i ω, X i ω 0 = if ω i then (1 : ℝ) else 0 := by
    intro i ω
    cases h : ω i <;> simp [X, twoCornerPos, h]
  have hcoord_int : ∫ ω, X 0 ω 0 ∂P = 1 / 2 := by
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hcomp : ∀ ω : ℕ → Bool, X 0 ω 0 = f (ω 0) := fun ω ↦ hcoord_eval 0 ω
    simp_rw [hcomp]
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable, hmap_eval 0]
    simp only [fairBoolMeasure]
    rw [integral_add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [f, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    norm_num
  have hcoord_sq_int : ∫ ω, (X 0 ω 0) ^ 2 ∂P = 1 / 2 := by
    have hsq : ∀ ω, (X 0 ω 0) ^ 2 = X 0 ω 0 := by
      intro ω
      rw [hcoord_eval 0 ω]
      cases ω 0 <;> norm_num
    simp_rw [hsq]
    exact hcoord_int
  have hmeas_proj0 : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  have hcoord_memLp : MemLp (fun ω ↦ X 0 ω 0) 2 P := by
    refine MemLp.of_bound
      ((hmeas_proj0.comp (hmeas_pos.comp (measurable_pi_apply 0))).aestronglyMeasurable) 1 ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [hcoord_eval 0 ω]
    cases ω 0 <;> simp
  have hcoord_var : Var[fun ω ↦ X 0 ω 0; P] = 1 / 4 := by
    rw [variance_eq_sub hcoord_memLp]
    change (∫ ω, (X 0 ω 0) ^ 2 ∂P) - (∫ ω, X 0 ω 0 ∂P) ^ 2 = 1 / 4
    rw [hcoord_sq_int, hcoord_int]
    norm_num
  have hcoord_indep : iIndepFun (fun i ω ↦ X i ω 0) P :=
    hindep.comp (fun _ v ↦ v 0) (fun _ ↦ hmeas_proj0)
  have hcoord_ident : ∀ i, IdentDistrib (fun ω ↦ X i ω 0) (fun ω ↦ X 0 ω 0) P P :=
    fun i ↦ (hident i).comp hmeas_proj0
  have hcoord_le1 : ∀ᵐ ω ∂P, X 0 ω 0 ≤ 1 := by
    refine ae_of_all _ fun ω ↦ ?_
    rw [hcoord_eval 0 ω]
    cases ω 0 <;> norm_num
  have hV_pos : 0 < commVolume3D (1 / 2) := commVolume3D_pos (by norm_num)
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω 0 - (n : ℝ) * (1 / 2)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (1 / 4 : ℝ≥0)) := by
    have hv_eq : Var[fun ω ↦ X 0 ω 0; P].toNNReal = (1 / 4 : ℝ≥0) := by
      ext
      rw [hcoord_var]
      norm_num
    have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[fun ω ↦ X 0 ω 0; P].toNNReal)
        (gaussianReal 0 (1 / 4 : ℝ≥0)) := by
      rw [hv_eq]
      exact ⟨aemeasurable_id, Measure.map_id⟩
    simpa only [hcoord_int] using
      lem_nodeDistribution_coord_clt (j := 0) hmemLp_X0 hindep hident hY
  refine ⟨ℕ → Bool, inferInstance, P, inferInstance, X, hindep, hident, hmemLp_X0, hp_eq,
    hcoord_var, ?_, ?_, hclt⟩
  · intro n hn μ v
    refine ⟨?_, ?_, ?_⟩
    · exact not_hasLaw_gaussianReal_nodeCountInRegion hindep hident Metric.isOpen_ball.measurableSet
        (by rw [hp_eq]; norm_num) (by rw [hp_eq]; norm_num) hn μ v
    · exact not_hasLaw_gaussianReal_spatialRegionDensity hindep hident
        Metric.isOpen_ball.measurableSet (by rw [hp_eq]; norm_num) (by rw [hp_eq]; norm_num)
        hV_pos hn μ v
    · exact not_hasLaw_gaussianReal_sampleMean_of_ae_le hcoord_indep hcoord_ident hcoord_memLp
        (by rw [hcoord_var]; norm_num) hcoord_le1 hn μ v
  · intro n hn
    exact variance_sampleMean_ne_single hcoord_indep hcoord_ident hcoord_memLp
      (by rw [hcoord_var]; norm_num) hn

end Papers.arxiv_2105_02608
