module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2108_01302.FolnerDensity

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2108_01302.GroupRotation

/-!
# Multiple Ergodic Averages for Compact Abelian Group Rotations

Formalization of `L²(m)` membership and multiple ergodic Følner average convergence for
compact abelian group rotations along dense-image homomorphisms for John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 465–470).

## Main declarations

* `memLp_prod_groupRotation`
* `memLp_integral_prod_groupRotation`
* `tendsto_folnerAverage_prod_groupRotation`

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{eqn:KroneckerBirkhoff}` (lines 465–470):
  `memLp_prod_groupRotation`,
  `memLp_integral_prod_groupRotation`,
  `tendsto_folnerAverage_prod_groupRotation`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise symmDiff

namespace Papers.arxiv_2108_01302

section MultipleErgodicAverages

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K] [TopologicalSpace K]
  [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]

private lemma tendsto_finsetSum_zero {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ}
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, u i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma measurePreserving_add_zsmul [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m] (c : ℤ) :
    MeasurePreserving (fun p : K × K ↦ p.1 + c • p.2) (m.prod m) m := by
  have hmeas : Measurable (fun p : K × K ↦ p.1 + c • p.2) :=
    measurable_fst.add ((continuous_zsmul c).measurable.comp measurable_snd)
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs)]
  have hfib : ∀ y : K,
      m ((fun x : K ↦ (x, y)) ⁻¹' ((fun p : K × K ↦ p.1 + c • p.2) ⁻¹' s)) = m s := by
    intro y
    have hpre : (fun x : K ↦ (x, y)) ⁻¹' ((fun p : K × K ↦ p.1 + c • p.2) ⁻¹' s) =
        (c • y + ·) ⁻¹' s := by
      ext x; simp [add_comm]
    rw [hpre, measure_preimage_add]
  simp only [hfib, lintegral_const, measure_univ, mul_one]

private lemma ae_norm_le_toReal_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hne : eLpNorm f ⊤ μ ≠ ⊤ := hf.eLpNorm_ne_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hne ⊢
  refine (ENNReal.ofReal_le_iff_le_toReal hne).mp ?_
  rw [ofReal_norm (f x)]
  exact hx

/-- Every shifted finite product `k ↦ ∏ i, f i (k + c i • ρ g)` of `L^∞` functions on `K` lies in
`L²(m)`. -/
theorem memLp_prod_groupRotation
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    (ρ : G →+ K) {d : ℕ} (c : Fin d → ℤ) {f : Fin d → K → ℂ} (hf : ∀ i, MemLp (f i) ⊤ m)
    (g : G) :
    MemLp (fun k : K ↦ ∏ i : Fin d, f i (k + c i • ρ g)) 2 m := by
  have hshift : ∀ i : Fin d, MemLp (fun k : K ↦ f i (k + c i • ρ g)) ⊤ m := fun i ↦ by
    have hmp : MeasurePreserving (fun k : K ↦ k + c i • ρ g) m m := by
      have hcomm : (fun k : K ↦ k + c i • ρ g) = (c i • ρ g + ·) := by ext k; exact add_comm _ _
      rw [hcomm]; exact measurePreserving_add_left m (c i • ρ g)
    exact (hf i).comp_measurePreserving hmp
  have hprod : MemLp (fun k : K ↦ ∏ i : Fin d, f i (k + c i • ρ g)) ⊤ m := by
    have hM : ∀ i : Fin d, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ k ∂m, ‖f i (k + c i • ρ g)‖ ≤ M := fun i ↦
      ⟨(eLpNorm (fun k ↦ f i (k + c i • ρ g)) ⊤ m).toReal, ENNReal.toReal_nonneg,
        ae_norm_le_toReal_eLpNorm_top (hshift i)⟩
    choose M hM_nn hM_ae using hM
    have hmeas : AEStronglyMeasurable (fun k : K ↦ ∏ i : Fin d, f i (k + c i • ρ g)) m :=
      Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ (hshift i).aestronglyMeasurable
    refine memLp_top_of_bound hmeas (∏ i : Fin d, M i) ?_
    filter_upwards [ae_all_iff.mpr hM_ae] with k hk
    rw [norm_prod]
    gcongr with i
    exact hk i
  exact hprod.mono_exponent (by simp)

/-- Under `[MeasurableAdd₂ K]`, the Haar-averaged multiple product
`k ↦ ∫ s, ∏ i, f i (k + c i • s) ∂m` of `L^∞` functions on `K` lies in `L²(m)`. -/
theorem memLp_integral_prod_groupRotation [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {d : ℕ} (c : Fin d → ℤ) {f : Fin d → K → ℂ} (hf : ∀ i, MemLp (f i) ⊤ m) :
    MemLp (fun k : K ↦ ∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) 2 m := by
  have hjoint : ∀ i : Fin d,
      MemLp (fun p : K × K ↦ f i (p.1 + c i • p.2)) ⊤ (m.prod m) := fun i ↦
    (hf i).comp_measurePreserving (measurePreserving_add_zsmul m (c i))
  have hM : ∀ i : Fin d,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ p ∂(m.prod m), ‖f i (p.1 + c i • p.2)‖ ≤ M := fun i ↦
    ⟨(eLpNorm (fun p : K × K ↦ f i (p.1 + c i • p.2)) ⊤ (m.prod m)).toReal,
      ENNReal.toReal_nonneg, ae_norm_le_toReal_eLpNorm_top (hjoint i)⟩
  choose M hM_nn hM_ae using hM
  have hprod_meas : AEStronglyMeasurable
      (fun p : K × K ↦ ∏ i : Fin d, f i (p.1 + c i • p.2)) (m.prod m) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ (hjoint i).aestronglyMeasurable
  have hprod_ae : ∀ᵐ p ∂(m.prod m),
      ‖∏ i : Fin d, f i (p.1 + c i • p.2)‖ ≤ ∏ i : Fin d, M i := by
    filter_upwards [ae_all_iff.mpr hM_ae] with p hp
    rw [norm_prod]
    gcongr with i
    exact hp i
  have hint_meas : AEStronglyMeasurable
      (fun k : K ↦ ∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) m :=
    hprod_meas.integral_prod_right'
  have htop : MemLp (fun k : K ↦ ∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) ⊤ m := by
    refine memLp_top_of_bound hint_meas (∏ i : Fin d, M i) ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with k hk
    calc ‖∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m‖
        ≤ ∫ s : K, ‖∏ i : Fin d, f i (k + c i • s)‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ _s : K, (∏ i : Fin d, M i) ∂m :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) hk
      _ = ∏ i : Fin d, M i := by simp
  exact htop.mono_exponent (by simp)

/-- **Multiple ergodic averages for compact abelian group rotations**: for a dense-image
homomorphism `ρ : G →+ K`, a Følner sequence `F` in `G`, integer shifts `c : Fin d → ℤ`, and
`L^∞` functions `f : Fin d → K → ℂ`, the `L²(m)` Følner averages of
`k ↦ ∏ i, f i (k + c i • ρ g)` converge in `L²(m)` to
`k ↦ ∫ s, ∏ i, f i (k + c i • s) ∂m`. -/
theorem tendsto_folnerAverage_prod_groupRotation [CompactSpace K] [T2Space K] [MeasurableAdd₂ K]
    (m : Measure K) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {ρ : G →+ K} (hρ : DenseRange ρ) {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {d : ℕ} (c : Fin d → ℤ) {f : Fin d → K → ℂ} (hf : ∀ i, MemLp (f i) ⊤ m) :
    Tendsto
      (fun n ↦ (((F n).card : ℂ)⁻¹) •
        ∑ g ∈ F n, (memLp_prod_groupRotation m ρ c hf g).toLp _)
      atTop (𝓝 ((memLp_integral_prod_groupRotation m c hf).toLp _)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M₀ : ℝ := max 1 (∑ i : Fin d, (eLpNorm (f i) ⊤ m).toReal)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfM₀ : ∀ i : Fin d, ∀ᵐ k ∂m, ‖f i k‖ ≤ M₀ := fun i ↦ by
    filter_upwards [ae_norm_le_toReal_eLpNorm_top (hf i)] with k hk
    exact hk.trans <| (Finset.single_le_sum (f := fun j : Fin d ↦ (eLpNorm (f j) ⊤ m).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans (le_max_right _ _)
  let M : ℝ := 2 * M₀ + 1
  have hM_pos : 0 < M := by linarith
  have hC_pos : 0 < (d : ℝ) * M ^ (d - 1) + 1 := by positivity
  let δ : ℝ := ε / (6 * ((d : ℝ) * M ^ (d - 1) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, a, χ, hp_cont, hpM, hp_memLp, hf_sub_p, -⟩ :=
    exists_trigPoly_approx_finFamily m hf hM₀_pos hfM₀ hδ
  let p : Fin d → K → ℂ := fun i k ↦ ∑ j : Fin (N i), a i j * (χ i j (Multiplicative.ofAdd k) : ℂ)
  let idxType := ∀ i : Fin d, Fin (N i)
  have hprod_expand : ∀ (k s : K),
      (∏ i : Fin d, p i (k + c i • s)) =
        ∑ σ : idxType, (∏ i : Fin d, a i (σ i)) *
          ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) *
          ((∏ i : Fin d, (χ i (σ i)) ^ (c i)) (Multiplicative.ofAdd s) : ℂ) := by
    intro k s
    simp only [p]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h1 : ∀ i : Fin d,
        a i (σ i) * (χ i (σ i) (Multiplicative.ofAdd (k + c i • s)) : ℂ) =
        a i (σ i) * (χ i (σ i) (Multiplicative.ofAdd k) : ℂ) *
          (((χ i (σ i)) ^ (c i)) (Multiplicative.ofAdd s) : ℂ) := fun i ↦ by
      rw [ofAdd_add, map_mul, Circle.coe_mul, ofAdd_zsmul, map_zpow, ← char_zpow_apply, mul_assoc]
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      rw [coe_finset_prod_char]
    · rw [coe_finset_prod_char]
  let ψ_σ : idxType → (Multiplicative K →ₜ* Circle) := fun σ ↦
    ∏ i : Fin d, (χ i (σ i)) ^ (c i)
  have htrig_unif :
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : K,
        ‖(((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g)) -
          ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m‖ < ε / 3 := by
    have hlim :
        Tendsto (fun n ↦ ∑ σ : idxType, ‖∏ i : Fin d, a i (σ i)‖ *
          ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (ψ_σ σ (Multiplicative.ofAdd (ρ g)) : ℂ) -
            ∫ s : K, (ψ_σ σ (Multiplicative.ofAdd s) : ℂ) ∂m‖) atTop (𝓝 0) := by
      refine tendsto_finsetSum_zero Finset.univ fun σ _ ↦ ?_
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_folnerAverage_character_groupRotation m hρ hF (ψ_σ σ))
      simpa only [mul_zero] using h1.const_mul ‖∏ i : Fin d, a i (σ i)‖
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 3) (by positivity)
    refine ⟨N₀, fun n hn k ↦ ?_⟩
    have hbd := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hbd
    have hsum_eq :
        (((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g)) -
          ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m =
        ∑ σ : idxType, (∏ i : Fin d, a i (σ i)) *
          ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) *
          ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (ψ_σ σ (Multiplicative.ofAdd (ρ g)) : ℂ) -
            ∫ s : K, (ψ_σ σ (Multiplicative.ofAdd s) : ℂ) ∂m) := by
      simp_rw [hprod_expand]
      rw [integral_finsetSum]
      · rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [integral_const_mul, ← Finset.mul_sum]
        dsimp only [ψ_σ]; ring
      · intro σ _
        exact (continuous_const.mul (continuous_subtype_val.comp
          ((map_continuous (ψ_σ σ)).comp continuous_ofAdd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hsum_eq]
    calc ‖∑ σ : idxType, (∏ i : Fin d, a i (σ i)) *
            ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) *
            ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (ψ_σ σ (Multiplicative.ofAdd (ρ g)) : ℂ) -
              ∫ s : K, (ψ_σ σ (Multiplicative.ofAdd s) : ℂ) ∂m)‖
        ≤ ∑ σ : idxType, ‖(∏ i : Fin d, a i (σ i)) *
            ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) *
            ((((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (ψ_σ σ (Multiplicative.ofAdd (ρ g)) : ℂ) -
              ∫ s : K, (ψ_σ σ (Multiplicative.ofAdd s) : ℂ) ∂m)‖ := norm_sum_le _ _
      _ = ∑ σ : idxType, ‖∏ i : Fin d, a i (σ i)‖ *
            ‖(((F n).card : ℂ)⁻¹) * ∑ g ∈ F n, (ψ_σ σ (Multiplicative.ofAdd (ρ g)) : ℂ) -
              ∫ s : K, (ψ_σ σ (Multiplicative.ofAdd s) : ℂ) ∂m‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
      _ < ε / 3 := hbd
  have hδ_bound : M ^ (d - 1) * ((d : ℝ) * (2 * δ)) ≤ ε / 3 := by
    have hle : M ^ (d - 1) * ((d : ℝ) * (2 * δ)) = 2 * ((d : ℝ) * M ^ (d - 1)) * δ := by ring
    rw [hle]
    have hlt1 : (d : ℝ) * M ^ (d - 1) ≤ (d : ℝ) * M ^ (d - 1) + 1 := by linarith
    calc 2 * ((d : ℝ) * M ^ (d - 1)) * δ
        ≤ 2 * ((d : ℝ) * M ^ (d - 1) + 1) * δ := by nlinarith
      _ = ε / 3 := by dsimp only [δ]; field_simp [hC_pos.ne']; ring
  have hdiff_shift : ∀ g : G,
      ‖(memLp_prod_groupRotation m ρ c hf g).toLp _ -
        (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _‖ ≤ ε / 3 := by
    intro g
    have hshift_ae : ∀ i : Fin d, ∀ᵐ k ∂m, ‖f i (k + c i • ρ g)‖ ≤ M := fun i ↦ by
      have hmp : MeasurePreserving (fun k : K ↦ k + c i • ρ g) m m := by
        have hcomm : (fun k : K ↦ k + c i • ρ g) = (c i • ρ g + ·) := by ext k; exact add_comm _ _
        rw [hcomm]; exact measurePreserving_add_left m (c i • ρ g)
      filter_upwards [hmp.quasiMeasurePreserving.ae (hfM₀ i)] with k hk
      linarith
    have hpt : ∀ᵐ k ∂m,
        ‖(∏ i : Fin d, f i (k + c i • ρ g)) - (∏ i : Fin d, p i (k + c i • ρ g))‖ ≤
          M ^ (d - 1) * ∑ i : Fin d, ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖ := by
      filter_upwards [ae_all_iff.mpr hshift_ae] with k hk
      exact norm_fin_prod_sub_prod_le hM_pos.le hk (fun i ↦ hpM i _)
    have heLp_le :
        eLpNorm (fun k ↦ (∏ i : Fin d, f i (k + c i • ρ g)) -
            (∏ i : Fin d, p i (k + c i • ρ g))) 2 m ≤ ENNReal.ofReal (ε / 3) := by
      have hdiff_meas : AEStronglyMeasurable
          (fun k ↦ (∏ i : Fin d, f i (k + c i • ρ g)) -
            (∏ i : Fin d, p i (k + c i • ρ g))) m :=
        (memLp_prod_groupRotation m ρ c hf g).aestronglyMeasurable.sub
          (memLp_prod_groupRotation m ρ c hp_memLp g).aestronglyMeasurable
      calc eLpNorm (fun k ↦ (∏ i : Fin d, f i (k + c i • ρ g)) -
              (∏ i : Fin d, p i (k + c i • ρ g))) 2 m
          ≤ eLpNorm (fun k ↦ M ^ (d - 1) *
              ∑ i : Fin d, ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) 2 m :=
            eLpNorm_mono_ae_real hdiff_meas hpt
        _ = ENNReal.ofReal (M ^ (d - 1)) *
              eLpNorm (fun k ↦ ∑ i : Fin d, ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) 2 m := by
            have hsmul : (fun k ↦ M ^ (d - 1) *
                ∑ i : Fin d, ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) =
                (M ^ (d - 1)) •
                  (fun k ↦ ∑ i : Fin d, ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) := rfl
            rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (pow_nonneg hM_pos.le _)]
        _ ≤ ENNReal.ofReal (M ^ (d - 1)) *
              ∑ i : Fin d, eLpNorm (fun k ↦ ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) 2 m := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsum_fn : (fun k : K ↦ ∑ i : Fin d, ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) =
                ∑ i : Fin d, fun k : K ↦ ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖ := by
              ext k; simp
            rw [hsum_fn]
            exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ ≤ ENNReal.ofReal (M ^ (d - 1)) * ∑ _i : Fin d, ENNReal.ofReal (2 * δ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            have hmp : MeasurePreserving (fun k : K ↦ k + c i • ρ g) m m := by
              have hcomm : (fun k : K ↦ k + c i • ρ g) = (c i • ρ g + ·) := by
                ext k; exact add_comm _ _
              rw [hcomm]; exact measurePreserving_add_left m (c i • ρ g)
            have heq_comp :
                eLpNorm (fun k ↦ ‖f i (k + c i • ρ g) - p i (k + c i • ρ g)‖) 2 m =
                  eLpNorm (fun k ↦ ‖f i k - p i k‖) 2 m :=
              eLpNorm_comp_measurePreserving
                (((hf i).aestronglyMeasurable.sub (hp_cont i).aestronglyMeasurable).norm) hmp
            rw [heq_comp, eLpNorm_norm (f := fun k ↦ f i k - p i k)
              ((hf i).aestronglyMeasurable.sub (hp_cont i).aestronglyMeasurable)]
            exact (hf_sub_p i).le
        _ = ENNReal.ofReal (M ^ (d - 1) * ((d : ℝ) * (2 * δ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
              ← ENNReal.ofReal_mul (pow_nonneg hM_pos.le _)]
        _ ≤ ENNReal.ofReal (ε / 3) := ENNReal.ofReal_le_ofReal hδ_bound
    rw [Lp.norm_def]
    have hcongr : eLpNorm ((memLp_prod_groupRotation m ρ c hf g).toLp _ -
        (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _) 2 m =
        eLpNorm (fun k ↦ (∏ i : Fin d, f i (k + c i • ρ g)) -
            (∏ i : Fin d, p i (k + c i • ρ g))) 2 m := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((memLp_prod_groupRotation m ρ c hf g).toLp _)
        ((memLp_prod_groupRotation m ρ c hp_memLp g).toLp _),
        (memLp_prod_groupRotation m ρ c hf g).coeFn_toLp,
        (memLp_prod_groupRotation m ρ c hp_memLp g).coeFn_toLp] with k hk1 hk2 hk3
      rw [hk1, Pi.sub_apply, hk2, hk3]
    rw [hcongr]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) heLp_le
  have hdiff_lim :
      ‖(memLp_integral_prod_groupRotation m c hf).toLp _ -
        (memLp_integral_prod_groupRotation m c hp_memLp).toLp _‖ ≤ ε / 3 := by
    have hjoint_ae : ∀ i : Fin d, ∀ᵐ q ∂(m.prod m), ‖f i (q.1 + c i • q.2)‖ ≤ M := fun i ↦ by
      filter_upwards [(measurePreserving_add_zsmul m (c i)).quasiMeasurePreserving.ae (hfM₀ i)]
        with q hq
      linarith
    have hpt_prod : ∀ᵐ q ∂(m.prod m),
        ‖(∏ i : Fin d, f i (q.1 + c i • q.2)) - (∏ i : Fin d, p i (q.1 + c i • q.2))‖ ≤
          M ^ (d - 1) * ∑ i : Fin d, ‖f i (q.1 + c i • q.2) - p i (q.1 + c i • q.2)‖ := by
      filter_upwards [ae_all_iff.mpr hjoint_ae] with q hq
      exact norm_fin_prod_sub_prod_le hM_pos.le hq (fun i ↦ hpM i _)
    have hint_diff_ae : ∀ᵐ k ∂m,
        ‖(∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) -
          (∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m)‖ ≤
          M ^ (d - 1) * ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m := by
      have hf_prod_int : Integrable (fun q : K × K ↦ ∏ i : Fin d, f i (q.1 + c i • q.2))
          (m.prod m) := by
        have hmeas : AEStronglyMeasurable (fun q : K × K ↦ ∏ i : Fin d, f i (q.1 + c i • q.2))
            (m.prod m) :=
          Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
            (hf i).aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_zsmul m (c i))
        refine Integrable.of_bound hmeas (M ^ d) ?_
        filter_upwards [ae_all_iff.mpr hjoint_ae] with q hq
        rw [norm_prod]
        calc ∏ i : Fin d, ‖f i (q.1 + c i • q.2)‖ ≤ ∏ _i : Fin d, M := by
              gcongr with i
              exact hq i
          _ = M ^ d := by simp
      have hp_prod_int : Integrable (fun q : K × K ↦ ∏ i : Fin d, p i (q.1 + c i • q.2))
          (m.prod m) :=
        Integrable.of_bound
          (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
            (hp_cont i).aestronglyMeasurable.comp_measurePreserving
              (measurePreserving_add_zsmul m (c i))) (M ^ d)
          (Eventually.of_forall fun q ↦ by
            rw [norm_prod]
            calc ∏ i : Fin d, ‖p i (q.1 + c i • q.2)‖ ≤ ∏ _i : Fin d, M := by
                  gcongr with i
                  exact hpM i _
              _ = M ^ d := by simp)
      have hterm_int : ∀ i : Fin d,
          Integrable (fun q : K × K ↦ ‖f i (q.1 + c i • q.2) - p i (q.1 + c i • q.2)‖)
            (m.prod m) := fun i ↦ by
        have hmeas := (((hf i).aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_add_zsmul m (c i))).sub
          ((hp_cont i).aestronglyMeasurable.comp_measurePreserving
            (measurePreserving_add_zsmul m (c i)))).norm
        refine Integrable.of_bound hmeas (2 * M) ?_
        filter_upwards [hjoint_ae i] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hpM i (q.1 + c i • q.2)])
      filter_upwards [Measure.ae_ae_of_ae_prod hpt_prod,
        hf_prod_int.prod_right_ae, hp_prod_int.prod_right_ae,
        ae_all_iff.mpr fun i ↦ (hterm_int i).prod_right_ae] with k hpt_k hf_k hp_k ht_k
      rw [← integral_sub hf_k hp_k]
      calc ‖∫ s : K, ((∏ i : Fin d, f i (k + c i • s)) -
              (∏ i : Fin d, p i (k + c i • s))) ∂m‖
          ≤ ∫ s : K, ‖(∏ i : Fin d, f i (k + c i • s)) -
              (∏ i : Fin d, p i (k + c i • s))‖ ∂m := norm_integral_le_integral_norm _
        _ ≤ ∫ s : K, M ^ (d - 1) *
              ∑ i : Fin d, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_finsetSum Finset.univ fun i _ ↦ ht_k i).const_mul _) hpt_k
        _ = M ^ (d - 1) * ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ht_k i]
    have hL2_term : ∀ i : Fin d,
        eLpNorm (fun k : K ↦ ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) 2 m ≤
          ENNReal.ofReal (2 * δ) := by
      intro i
      have hsq_int : Integrable
          (fun q : K × K ↦ ‖f i (q.1 + c i • q.2) - p i (q.1 + c i • q.2)‖ ^ 2) (m.prod m) := by
        have hmeas := ((((hf i).aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_add_zsmul m (c i))).sub
          ((hp_cont i).aestronglyMeasurable.comp_measurePreserving
            (measurePreserving_add_zsmul m (c i)))).norm).pow 2
        refine Integrable.of_bound hmeas ((2 * M) ^ 2) ?_
        filter_upwards [hjoint_ae i] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖f i (q.1 + c i • q.2) - p i (q.1 + c i • q.2)‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hpM i (q.1 + c i • q.2)])
        nlinarith [norm_nonneg (f i (q.1 + c i • q.2) - p i (q.1 + c i • q.2))]
      have hcs : ∀ᵐ k ∂m,
          (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) ^ 2 ≤
            ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m := by
        filter_upwards [hsq_int.prod_right_ae] with k hk
        have h1_int : Integrable (fun s : K ↦ ‖f i (k + c i • s) - p i (k + c i • s)‖) m := by
          have hm : AEStronglyMeasurable
              (fun s : K ↦ ‖f i (k + c i • s) - p i (k + c i • s)‖) m := by
            have hsq_eq : (fun s : K ↦ ‖f i (k + c i • s) - p i (k + c i • s)‖) =
                fun s ↦ Real.sqrt (‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2) := by
              ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
            rw [hsq_eq]
            exact Real.continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable
          exact Integrable.mono' (hk.add (integrable_const 1)) hm (Eventually.of_forall fun s ↦ by
            simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            nlinarith [sq_nonneg (‖f i (k + c i • s) - p i (k + c i • s)‖ - 1)])
        have hsq_nonneg : 0 ≤ ∫ s : K,
            (‖f i (k + c i • s) - p i (k + c i • s)‖ -
              ∫ t : K, ‖f i (k + c i • t) - p i (k + c i • t)‖ ∂m) ^ 2 ∂m :=
          integral_nonneg fun _ ↦ sq_nonneg _
        set μk : ℝ := ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m
        have hexp : ∫ s : K, (‖f i (k + c i • s) - p i (k + c i • s)‖ - μk) ^ 2 ∂m =
            (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) - μk ^ 2 := by
          have hsub_int : Integrable
              ((fun s ↦ ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2) -
                fun s ↦ 2 * ‖f i (k + c i • s) - p i (k + c i • s)‖ * μk) m :=
            hk.sub ((h1_int.const_mul 2).mul_const μk)
          calc ∫ s : K, (‖f i (k + c i • s) - p i (k + c i • s)‖ - μk) ^ 2 ∂m
              = ∫ s : K, ((‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 -
                  2 * ‖f i (k + c i • s) - p i (k + c i • s)‖ * μk) + μk ^ 2) ∂m := by
                refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_); ring
            _ = (∫ s : K, (‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 -
                  2 * ‖f i (k + c i • s) - p i (k + c i • s)‖ * μk) ∂m) +
                  ∫ _s : K, μk ^ 2 ∂m :=
                integral_add hsub_int (integrable_const (μk ^ 2))
            _ = (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) -
                  (∫ s : K, 2 * ‖f i (k + c i • s) - p i (k + c i • s)‖ * μk ∂m) +
                  ∫ _s : K, μk ^ 2 ∂m := by
                rw [integral_sub hk ((h1_int.const_mul 2).mul_const μk)]
            _ = (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) - μk ^ 2 := by
                rw [integral_mul_const, integral_const_mul, integral_const]
                simp only [probReal_univ, one_smul, μk]; ring
        linarith
      have hlint :
          ∫⁻ k : K, ‖∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m‖ₑ ^ (2 : ℝ) ∂m ≤
            ∫⁻ k : K,
              ENNReal.ofReal (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) ∂m := by
        refine lintegral_mono_ae ?_
        filter_upwards [hcs] with k hk
        have hnn : 0 ≤ ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.eNorm_eq_ofReal hnn, ENNReal.rpow_two, ← ENNReal.ofReal_pow hnn 2]
        exact ENNReal.ofReal_le_ofReal hk
      have hprod_eval :
          ∫ k : K, (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) ∂m =
            ∫ x : K, ‖f i x - p i x‖ ^ 2 ∂m := by
        rw [← integral_prod _ hsq_int]
        have hg_asm : AEStronglyMeasurable (fun x : K ↦ ‖f i x - p i x‖ ^ 2) m :=
          (((hf i).aestronglyMeasurable.sub (hp_cont i).aestronglyMeasurable).norm.pow 2)
        have hmp := measurePreserving_add_zsmul m (c i)
        have hg_asm' : AEStronglyMeasurable (fun x : K ↦ ‖f i x - p i x‖ ^ 2)
            ((m.prod m).map fun q : K × K ↦ q.1 + c i • q.2) := hmp.map_eq.symm ▸ hg_asm
        calc ∫ q : K × K, ‖f i (q.1 + c i • q.2) - p i (q.1 + c i • q.2)‖ ^ 2 ∂(m.prod m)
            = ∫ x : K, ‖f i x - p i x‖ ^ 2 ∂((m.prod m).map fun q : K × K ↦ q.1 + c i • q.2) :=
              (integral_map hmp.measurable.aemeasurable hg_asm').symm
          _ = ∫ x : K, ‖f i x - p i x‖ ^ 2 ∂m := by rw [hmp.map_eq]
      have hmeas_avg : AEStronglyMeasurable
          (fun k : K ↦ ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) m :=
        ((((hf i).aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_add_zsmul m (c i))).sub
          ((hp_cont i).aestronglyMeasurable.comp_measurePreserving
            (measurePreserving_add_zsmul m (c i)))).norm).integral_prod_right'
      have heLp_sq :
          eLpNorm (fun k : K ↦ ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) 2 m ≤
            eLpNorm (fun x : K ↦ f i x - p i x) 2 m := by
        change _ ≤ eLpNorm (f i - p i) 2 m
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hmeas_avg,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
            ((hf i).aestronglyMeasurable.sub (hp_cont i).aestronglyMeasurable)]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ∫⁻ k : K, ‖∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m‖ₑ ^ (2 : ℝ) ∂m
            ≤ ∫⁻ k : K,
                ENNReal.ofReal (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) ∂m :=
              hlint
          _ = ENNReal.ofReal
                (∫ k : K, (∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ^ 2 ∂m) ∂m) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hsq_int.integral_prod_left
                (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
          _ = ENNReal.ofReal (∫ x : K, ‖f i x - p i x‖ ^ 2 ∂m) := by rw [hprod_eval]
          _ = ∫⁻ x : K, ‖f i x - p i x‖ₑ ^ (2 : ℝ) ∂m := by
              have hfx : Integrable (fun x : K ↦ ‖f i x - p i x‖ ^ 2) m :=
                (MemLp.norm (((hf i).mono_exponent (by simp)).sub
                  ((hp_memLp i).mono_exponent (by simp)))).integrable_sq
              rw [ofReal_integral_eq_lintegral_ofReal hfx
                (Eventually.of_forall fun _ ↦ sq_nonneg _)]
              refine lintegral_congr fun x ↦ ?_
              rw [ENNReal.ofReal_pow (norm_nonneg (f i x - p i x)) 2,
                ofReal_norm (f i x - p i x)]
              norm_cast
      exact heLp_sq.trans (hf_sub_p i).le
    have heLp_le :
        eLpNorm (fun k : K ↦ (∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) -
            (∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m)) 2 m ≤ ENNReal.ofReal (ε / 3) := by
      have hdiff_meas : AEStronglyMeasurable
          (fun k : K ↦ (∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) -
            (∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m)) m :=
        (memLp_integral_prod_groupRotation m c hf).aestronglyMeasurable.sub
          (memLp_integral_prod_groupRotation m c hp_memLp).aestronglyMeasurable
      calc eLpNorm (fun k : K ↦ (∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) -
              (∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m)) 2 m
          ≤ eLpNorm (fun k : K ↦ M ^ (d - 1) *
              ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) 2 m :=
            eLpNorm_mono_ae_real hdiff_meas hint_diff_ae
        _ = ENNReal.ofReal (M ^ (d - 1)) *
              eLpNorm (fun k : K ↦
                ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) 2 m := by
            have hsmul : (fun k : K ↦ M ^ (d - 1) *
                ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) =
                (M ^ (d - 1)) • (fun k : K ↦
                  ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) := rfl
            rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (pow_nonneg hM_pos.le _)]
        _ ≤ ENNReal.ofReal (M ^ (d - 1)) *
              ∑ i : Fin d, eLpNorm
                (fun k : K ↦ ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) 2 m := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsum_fn :
                (fun k : K ↦ ∑ i : Fin d, ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m) =
                  ∑ i : Fin d, fun k : K ↦
                    ∫ s : K, ‖f i (k + c i • s) - p i (k + c i • s)‖ ∂m := by
              ext k; simp
            rw [hsum_fn]
            exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ ≤ ENNReal.ofReal (M ^ (d - 1)) * ∑ _i : Fin d, ENNReal.ofReal (2 * δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hL2_term i) (by positivity)
        _ = ENNReal.ofReal (M ^ (d - 1) * ((d : ℝ) * (2 * δ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
              ← ENNReal.ofReal_mul (pow_nonneg hM_pos.le _)]
        _ ≤ ENNReal.ofReal (ε / 3) := ENNReal.ofReal_le_ofReal hδ_bound
    rw [Lp.norm_def]
    have hcongr : eLpNorm ((memLp_integral_prod_groupRotation m c hf).toLp _ -
        (memLp_integral_prod_groupRotation m c hp_memLp).toLp _) 2 m =
        eLpNorm (fun k : K ↦ (∫ s : K, (∏ i : Fin d, f i (k + c i • s)) ∂m) -
            (∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m)) 2 m := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((memLp_integral_prod_groupRotation m c hf).toLp _)
        ((memLp_integral_prod_groupRotation m c hp_memLp).toLp _),
        (memLp_integral_prod_groupRotation m c hf).coeFn_toLp,
        (memLp_integral_prod_groupRotation m c hp_memLp).coeFn_toLp] with k hk1 hk2 hk3
      rw [hk1, Pi.sub_apply, hk2, hk3]
    rw [hcongr]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) heLp_le
  obtain ⟨N₀, hN₀⟩ := htrig_unif
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  let avg_f := (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (memLp_prod_groupRotation m ρ c hf g).toLp _
  let avg_p := (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _
  let lim_f := (memLp_integral_prod_groupRotation m c hf).toLp _
  let lim_p := (memLp_integral_prod_groupRotation m c hp_memLp).toLp _
  have h1 : ‖avg_f - avg_p‖ ≤ ε / 3 := by
    have hcard_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.card_pos n)
    have hsub : avg_f - avg_p = (((F n).card : ℂ)⁻¹) •
        ∑ g ∈ F n, ((memLp_prod_groupRotation m ρ c hf g).toLp _ -
          (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _) := by
      dsimp only [avg_f, avg_p]; rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, norm_smul, norm_inv, Complex.norm_natCast]
    calc (((F n).card : ℝ)⁻¹) *
          ‖∑ g ∈ F n, ((memLp_prod_groupRotation m ρ c hf g).toLp _ -
            (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _)‖
        ≤ (((F n).card : ℝ)⁻¹) *
          ∑ g ∈ F n, ‖(memLp_prod_groupRotation m ρ c hf g).toLp _ -
            (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ (((F n).card : ℝ)⁻¹) * ∑ _g ∈ F n, (ε / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hdiff_shift g)
            (inv_nonneg.mpr hcard_pos.le)
      _ = ε / 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have h2 : ‖avg_p - lim_p‖ < ε / 3 := by
    have hae : (avg_p - lim_p : Lp ℂ 2 m) =ᵐ[m] fun k : K ↦
        (((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g)) -
          ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m := by
      have hsum_ae : (∑ g ∈ F n, (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _ :
          Lp ℂ 2 m) =ᵐ[m] fun k : K ↦ ∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g) := by
        filter_upwards [Lp.coeFn_finsetSum (F n)
          (fun g ↦ (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _),
          (ae_ball_iff (Finset.countable_toSet (F n))).mpr
            (fun g _ ↦ (memLp_prod_groupRotation m ρ c hp_memLp g).coeFn_toLp)] with k hk1 hk2
        rw [hk1, Finset.sum_apply]
        exact Finset.sum_congr rfl fun g hg ↦ hk2 g hg
      filter_upwards [Lp.coeFn_sub avg_p lim_p,
        Lp.coeFn_smul (((F n).card : ℂ)⁻¹)
          (∑ g ∈ F n, (memLp_prod_groupRotation m ρ c hp_memLp g).toLp _),
        hsum_ae, (memLp_integral_prod_groupRotation m c hp_memLp).coeFn_toLp]
        with k hk1 hk2 hk3 hk4
      rw [hk1, Pi.sub_apply]
      change avg_p k - lim_p k = _
      dsimp only [avg_p, lim_p]
      rw [hk2, Pi.smul_apply, smul_eq_mul, hk3, hk4]
    have hcont_lim : Continuous (fun k : K ↦ ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m) := by
      have hEq : (fun k : K ↦ ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m) =
          fun k : K ↦ ∑ σ : idxType, (∏ i : Fin d, a i (σ i)) *
            ((∏ i : Fin d, χ i (σ i)) (Multiplicative.ofAdd k) : ℂ) *
            ∫ s : K, (ψ_σ σ (Multiplicative.ofAdd s) : ℂ) ∂m := by
        ext k
        simp_rw [hprod_expand]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
        · intro σ _
          exact (continuous_const.mul (continuous_subtype_val.comp
            ((map_continuous (ψ_σ σ)).comp continuous_ofAdd))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [hEq]
      exact continuous_finsetSum Finset.univ fun σ _ ↦
        (continuous_const.mul (continuous_subtype_val.comp
          ((map_continuous (∏ i : Fin d, χ i (σ i))).comp continuous_ofAdd))).mul continuous_const
    have hcont_diff_val : Continuous (fun k : K ↦
        (((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g)) -
          ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m) := by
      have h1c : Continuous (fun k : K ↦
          (((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g))) :=
        continuous_const.mul (continuous_finsetSum (F n) fun g _ ↦
          continuous_finsetProd Finset.univ fun i _ ↦
            (hp_cont i).comp (continuous_id.add continuous_const))
      exact h1c.sub hcont_lim
    obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      hcont_diff_val.norm.continuousOn
    set B : ℝ := ‖(((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k₀ + c i • ρ g)) -
        ∫ s : K, (∏ i : Fin d, p i (k₀ + c i • s)) ∂m‖
    have hB_lt : B < ε / 3 := hN₀ n hn k₀
    have heLp_B : eLpNorm (avg_p - lim_p) 2 m ≤ ENNReal.ofReal B := by
      rw [eLpNorm_congr_ae hae]
      calc eLpNorm (fun k : K ↦
              (((F n).card : ℂ)⁻¹) * (∑ g ∈ F n, ∏ i : Fin d, p i (k + c i • ρ g)) -
                ∫ s : K, (∏ i : Fin d, p i (k + c i • s)) ∂m) 2 m
          ≤ eLpNorm (fun _ : K ↦ B) 2 m :=
            eLpNorm_mono_real hcont_diff_val.aestronglyMeasurable fun k ↦ hk₀ (Set.mem_univ k)
        _ = ENNReal.ofReal B := by
            rw [eLpNorm_const' (p := 2) (μ := m) B (by norm_num) (by simp), measure_univ,
              ENNReal.one_rpow, mul_one]
            exact Real.eNorm_eq_ofReal (norm_nonneg _)
    rw [Lp.norm_def]
    exact (ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) heLp_B).trans_lt hB_lt
  have hsplit : avg_f - lim_f = (avg_f - avg_p) + (avg_p - lim_p) + (lim_p - lim_f) := by abel
  have h3 : ‖lim_p - lim_f‖ ≤ ε / 3 := by rw [norm_sub_rev]; exact hdiff_lim
  rw [hsplit]
  calc ‖(avg_f - avg_p) + (avg_p - lim_p) + (lim_p - lim_f)‖
      ≤ ‖(avg_f - avg_p) + (avg_p - lim_p)‖ + ‖lim_p - lim_f‖ := norm_add_le _ _
    _ ≤ ‖avg_f - avg_p‖ + ‖avg_p - lim_p‖ + ‖lim_p - lim_f‖ := by
        linarith [norm_add_le (avg_f - avg_p) (avg_p - lim_p)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end MultipleErgodicAverages

end Papers.arxiv_2108_01302

end
