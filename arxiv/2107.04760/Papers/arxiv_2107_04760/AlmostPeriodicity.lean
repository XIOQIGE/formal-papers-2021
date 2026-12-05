module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2107_04760.FolnerNets
public import Papers.arxiv_2107_04760.ModelSets
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Papers.arxiv_2107_04760.NetDensityComparison
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Uniform Model-Set Density Convergence, Mean Almost Periodicity, and the Silver-Mean Model Set

This module formalizes Corollary 7.4 of Section 7.2 and all of Section 8 of *Leptin densities in
amenable groups* by Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru
(`arXiv:2107.04760`), together with an explicit non-periodic $\mathbb{Z}[\sqrt{2}]$ regular
model set witness, proved under standard Lean axioms.

Given locally compact Hausdorff Borel groups $G$ and $H$ equipped with left Haar measures $m_G$
and $m_H$ and a cut-and-project scheme $(G, H, \mathcal{L})$, we establish:
1. **Uniform Følner-net density estimates and convergence**: along any strong Følner net
   $(A_i)_{i \in \iota}$ in $G$, the normalized patch counts
   $\mathrm{card}(\Lambda_{W h} \cap A_i x) / m_G(A_i)$ satisfy uniform two-sided interior/closure
   window bounds in $(x, h) \in G \times H$, and converge uniformly in $(x, h)$ to
   $m_H(W) / \mathrm{covol}(\mathcal{L})$ whenever $W$ is Riemann-measurable.
2. **Right- and left-uniform mean almost periodicity**: definitions of
   `IsRightUniformlyMeanAlmostPeriodic` and `IsLeftUniformlyMeanAlmostPeriodic`, real-$\varepsilon$
   characterizations, symmetric relative-denseness equivalence ($T^{-1} = T$), and unimodular
   symmetric-set characterizations via translation invariance of `upperLeptinDensity`.
3. **Uniform and Følner-net mean almost periodicity of regular model sets**: the window-shift
   inclusion $\Lambda_W \triangle (\Lambda_W t) \subseteq \Lambda_{(W U) \cap (W^c U)}$ for
   $t \in \Lambda_U$, small-boundary neighborhood shrinking in $H$ for Riemann-measurable windows,
   right- and left-uniform mean almost periodicity of every regular model set, the Følner-net
   comparison $D^+_{\mathcal{A}}(\nu) \le L^+_\nu$, and left/right relative denseness of the
   mean almost periodic set $P_\varepsilon(\Lambda_W)$.
4. **Aperiodic silver-mean model set witness**: the concrete $\mathbb{Z}[\sqrt{2}]$ cut-and-project
   regular model set in $\mathrm{Multiplicative}\,\mathbb{R} \times
   \mathrm{Multiplicative}\,\mathbb{R}$, verifying `IsCutAndProjectScheme`, `IsRegularModelSet`,
   `HasLeptinDensity`, `IsRightUniformlyMeanAlmostPeriodic`, and strict aperiodicity.

## Main declarations

- **Uniform Følner-net model-set estimates**:
  `IsCutAndProjectScheme.pointMeasure_cutAndProjectSet_toReal_eq_ncard`,
  `IsCutAndProjectScheme.uniform_folner_pointMeasure_bounds`,
  `IsCutAndProjectScheme.uniform_folner_ncard_bounds`,
  `IsCutAndProjectScheme.uniform_folner_ncard_approx_of_isRiemannMeasurableWindow`.
- **Uniform mean almost periodicity and symmetric reductions**:
  `IsRightUniformlyMeanAlmostPeriodic`, `IsLeftUniformlyMeanAlmostPeriodic`,
  `isRightUniformlyMeanAlmostPeriodic_iff_real`, `isLeftUniformlyMeanAlmostPeriodic_iff_real`,
  `isLeftRelativelyDense_iff_isRightRelativelyDense_of_inv_eq`,
  `isRightUniformlyMeanAlmostPeriodic_iff_exists_symm`,
  `isLeftUniformlyMeanAlmostPeriodic_iff_exists_symm`.
- **Window-shift inclusions, regular model sets, and Følner-net almost periodicity**:
  `IsCutAndProjectScheme.cutAndProjectSet_symmDiff_mul_singleton_subset`,
  `IsCutAndProjectScheme.cutAndProjectSet_symmDiff_singleton_mul_subset`,
  `IsCutAndProjectScheme.exists_isCompactSymmNhdsOne_upperLeptinDensity_symmDiff_le`,
  `IsRegularModelSet.isRightUniformlyMeanAlmostPeriodic`,
  `IsRegularModelSet.isLeftUniformlyMeanAlmostPeriodic`,
  `IsFolnerNet.upperNetDensity_le_upperLeptinDensity`,
  `meanAlmostPeriodicSet`, `IsCutAndProjectScheme.upperNetDensity_symmDiff_cutAndProjectSet_le`,
  `IsRegularModelSet.isRelativelyDense_meanAlmostPeriodicSet`.
- **Silver-mean $\mathbb{Z}[\sqrt{2}]$ regular model set**:
  `silverMeanEmbedding`, `silverMeanLattice`, `silverMeanWindow`, `silverMeanModelSet`,
  `isCutAndProjectScheme_silverMeanLattice`, `isRegularModelSet_silverMeanModelSet`,
  `hasLeptinDensity_silverMeanModelSet`, `isRightUniformlyMeanAlmostPeriodic_silverMeanModelSet`,
  `silverMeanModelSet_mul_singleton_eq_self_iff`.

## Source correspondence

- `main.tex`, Section 7.2 (lines 1226–1269):
  - Corollary 7.4 (lines 1226–1232):
    `IsCutAndProjectScheme.uniform_folner_pointMeasure_bounds`,
    `IsCutAndProjectScheme.uniform_folner_ncard_bounds`,
    `IsCutAndProjectScheme.uniform_folner_ncard_approx_of_isRiemannMeasurableWindow`.
- `main.tex`, Section 8.1 (lines 1273–1287):
  - Definition 8.1 (lines 1277–1279): `IsRightUniformlyMeanAlmostPeriodic`,
    `isRightUniformlyMeanAlmostPeriodic_iff_real`.
  - Remark 8.2 (lines 1281–1284): `IsLeftUniformlyMeanAlmostPeriodic`,
    `isLeftRelativelyDense_iff_isRightRelativelyDense_of_inv_eq`,
    `isRightUniformlyMeanAlmostPeriodic_iff_exists_symm`,
    `isLeftUniformlyMeanAlmostPeriodic_iff_exists_symm`.
- `main.tex`, Section 8.2 (lines 1288–1324):
  - Theorem 8.3 (lines 1292–1294): `IsRegularModelSet.isRightUniformlyMeanAlmostPeriodic`,
    `IsRegularModelSet.isLeftUniformlyMeanAlmostPeriodic`.
  - Lemma 8.4 (lines 1298–1310):
    `IsCutAndProjectScheme.cutAndProjectSet_symmDiff_mul_singleton_subset`,
    `IsCutAndProjectScheme.exists_isCompactSymmNhdsOne_upperLeptinDensity_symmDiff_le`.
  - Følner-net estimate and relative denseness of $P_\varepsilon(\Lambda_W)$ (lines 1312–1319):
    `IsFolnerNet.upperNetDensity_le_upperLeptinDensity`, `meanAlmostPeriodicSet`,
    `IsCutAndProjectScheme.upperNetDensity_symmDiff_cutAndProjectSet_le`,
    `IsRegularModelSet.isRelativelyDense_meanAlmostPeriodicSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise symmDiff Topology

/-! ### 1. Uniform Følner-net density estimates and convergence for model sets -/

section UniformFolnerModelSets

private lemma isCompact_closure_mul_singleton {H : Type*} [Group H] [TopologicalSpace H]
    [ContinuousMul H] [T2Space H] {W : Set H} (hW : IsCompact (closure W)) (h : H) :
    IsCompact (closure (W * {h})) :=
  (hW.mul isCompact_singleton).closure_of_subset (mul_subset_mul_right subset_closure)

private lemma closure_subset_mul_of_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Set G} (hV : V ∈ 𝓝 (1 : G)) (T : Set G) :
    closure T ⊆ V * T := fun x hx ↦ by
  have hmem : {y : G | x * y⁻¹ ∈ V} ∈ 𝓝 x :=
    (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨y, hyV, hyT⟩ := mem_closure_iff_nhds.mp hx _ hmem
  exact ⟨x * y⁻¹, hyV, y, hyT, inv_mul_cancel_right x y⟩

private lemma measure_mul_singleton_right_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (m : Measure G) [m.IsMulRightInvariant] (S : Set G) (x : G) :
    m (S * {x}) = m S := by
  have hpre : S * {x} = (· * x⁻¹) ⁻¹' S := by
    ext y
    simp only [mul_singleton, mem_image, mem_preimage]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; simpa using ha,
      fun hy ↦ ⟨y * x⁻¹, hy, inv_mul_cancel_right y x⟩⟩
  rw [hpre, measure_preimage_mul_right]

namespace IsCutAndProjectScheme

section RealCountingEstimates

variable {G H ι : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

omit [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- For any relatively compact window $W \subseteq H$ and any compact set $K \subseteq G$, the
real-valued point measure `(pointMeasure (cutAndProjectSet L W) K).toReal` equals the finite
cardinality `((cutAndProjectSet L W ∩ K).ncard : ℝ)`. -/
theorem pointMeasure_cutAndProjectSet_toReal_eq_ncard {L : Subgroup (G × H)}
    (hL : IsCutAndProjectScheme L) {W : Set H} (hW : IsCompact (closure W))
    {K : Set G} (hK : IsCompact K) :
    (pointMeasure (cutAndProjectSet L W) K).toReal =
      ((cutAndProjectSet L W ∩ K).ncard : ℝ) := by
  have hlf := hL.isLocallyFiniteSet_cutAndProjectSet hW
  have hfin : (cutAndProjectSet L W ∩ K).Finite := isLocallyFiniteSet_iff.mp hlf K hK
  rw [hlf.pointMeasure_apply_eq_encard K, ← hfin.cast_ncard_eq,
    ENat.toENNReal_coe, ENNReal.toReal_natCast]

/-- Uniform two-sided Følner-net patch-density estimates for weak model sets: along any strong
Følner net $A : \iota \to \mathrm{Set}\,G$, the ratios
$\delta_{\Lambda_{W h}}(A_i x) / m_G(A_i)$ are asymptotically bounded between
$m_H(\mathring{W}) / \mathrm{covol}(\mathcal{L}) - \varepsilon$ and
$m_H(\overline{W}) / \mathrm{covol}(\mathcal{L}) + \varepsilon$ uniformly in
$(x, h) \in G \times H$. -/
theorem uniform_folner_pointMeasure_bounds
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W))
    {A : ι → Set G} (hA : IsStrongFolnerNet mG A) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → ∀ (x : G) (h : H),
      (mH (interior W)).toReal / (covolume L (G × H) (mG.prod mH)).toReal - ε ≤
        (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal /
          (mG (A i)).toReal ∧
      (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal /
          (mG (A i)).toReal ≤
        (mH (closure W)).toReal / (covolume L (G × H) (mG.prod mH)).toReal + ε := by
  obtain ⟨hAp, hAb⟩ := isStrongFolnerNet_iff.mp hA
  have := hL.isMulRightInvariant_left mG
  let cov : ℝ≥0∞ := covolume L (G × H) (mG.prod mH)
  obtain ⟨hcov_pos, hcov_lt⟩ := hL.covolume_prod_pos_and_lt_top mG mH
  have hcov_rpos : 0 < cov.toReal := ENNReal.toReal_pos hcov_pos.ne' hcov_lt.ne
  have hmW_lt : mH (closure W) < ⊤ := hW.measure_lt_top
  have hmInt_lt : mH (interior W) < ⊤ :=
    (measure_mono (interior_subset.trans subset_closure)).trans_lt hmW_lt
  -- Step 1: Uniform upper bound
  let η : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) * cov.toReal)
  have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (mul_pos (half_pos hε) hcov_rpos)
  obtain ⟨Ku, hKu_symm, hKu_est⟩ :=
    hL.exists_symmUnitCompactSets_covolume_mul_pointMeasure_le mG mH hW hη_pos
  have hKu_c : Ku ∈ compactSets G := symmUnitCompactSets_subset_compactSets hKu_symm
  have hKu_lim : Tendsto (fun i ↦ (mG (Ku * A i)).toReal / (mG (A i)).toReal) atTop (𝓝 1) := by
    have h1 := isNetLimit_iff_tendsto.mp (hA.isFolnerNet.isNetLimit_measure_mul_div_one hKu_c)
    simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
  let U_val : ℝ := (mH (closure W)).toReal / cov.toReal
  have hU_lim : Tendsto
      (fun i ↦ (U_val + ε / 2) * ((mG (Ku * A i)).toReal / (mG (A i)).toReal))
      atTop (𝓝 (U_val + ε / 2)) := by
    simpa using hKu_lim.const_mul (U_val + ε / 2)
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.mp <|
    hU_lim.eventually (Iio_mem_nhds (by linarith : U_val + ε / 2 < U_val + ε))
  have hupper : ∀ i, i₁ ≤ i → ∀ (x : G) (h : H),
      (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal / (mG (A i)).toReal ≤
        U_val + ε := by
    intro i hi x h
    have hAi := hAp i
    have hmAi_rpos : 0 < (mG (A i)).toReal :=
      ENNReal.toReal_pos hAi.2.ne' hAi.1.measure_lt_top.ne
    have hWh_c := isCompact_closure_mul_singleton hW h
    have hAx_c : IsCompact (A i * {x}) := hAi.1.mul isCompact_singleton
    have hlfWh := hL.isLocallyFiniteSet_cutAndProjectSet hWh_c
    have hpm_lt : pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) < ⊤ :=
      hlfWh.isFiniteMeasureOnCompacts_pointMeasure.lt_top_of_isCompact hAx_c
    have hmKuA_lt : mG (Ku * A i) < ⊤ := (hKu_c.1.mul hAi.1).measure_lt_top
    have hest := ((hKu_est hAx_c h).1.trans (hKu_est hAx_c h).2).trans_eq <| by
      rw [← mul_assoc, measure_mul_singleton_right_eq mG]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hmW_lt.ne, ENNReal.ofReal_ne_top⟩) hmKuA_lt.ne)
      hest
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hmW_lt.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (half_pos hε).le hcov_rpos.le)] at hreal
    have hdiv : (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal /
        (mG (A i)).toReal ≤
        (U_val + ε / 2) * ((mG (Ku * A i)).toReal / (mG (A i)).toReal) := by
      have hcov_div : (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal ≤
          (U_val + ε / 2) * (mG (Ku * A i)).toReal := by
        rw [← mul_le_mul_iff_right₀ hcov_rpos]
        refine hreal.trans_eq ?_
        dsimp [U_val]
        field_simp [hcov_rpos.ne']
      exact (div_le_div_of_nonneg_right hcov_div hmAi_rpos.le).trans_eq (mul_div_assoc _ _ _)
    exact hdiv.trans (hi₁ i hi).le
  -- Step 2: Uniform lower bound
  let L_val : ℝ := (mH (interior W)).toReal / cov.toReal
  by_cases hL_small : L_val ≤ ε / 2
  · refine ⟨i₁, fun i hi x h ↦ ⟨?_, hupper i hi x h⟩⟩
    have hnonneg : 0 ≤ (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal /
        (mG (A i)).toReal := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith
  · push Not at hL_small
    let c_real : ℝ := (L_val - ε / 2) * cov.toReal
    have hc_pos : 0 < c_real := mul_pos (by linarith) hcov_rpos
    have hc_lt : ENNReal.ofReal c_real < mH (interior W) := by
      rw [← ENNReal.ofReal_toReal hmInt_lt.ne]
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_pos.le).mpr ?_
      have hid : L_val * cov.toReal = (mH (interior W)).toReal :=
        div_mul_cancel₀ _ hcov_rpos.ne'
      dsimp only [c_real]
      linarith [mul_lt_mul_of_pos_right (by linarith : L_val - ε / 2 < L_val) hcov_rpos]
    obtain ⟨Kl, hKl_symm, hKl_est⟩ :=
      hL.exists_symmUnitCompactSets_le_covolume_mul_pointMeasure mG mH hW hc_lt
    obtain ⟨K₀, hK₀_symm, hK₀_est⟩ :=
      hL.exists_symmUnitCompactSets_covolume_mul_pointMeasure_le mG mH hW zero_lt_one
    obtain ⟨V, hV, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 1)
    have hKl_c : Kl ∈ compactSets G := symmUnitCompactSets_subset_compactSets hKl_symm
    have hK₀V_c : K₀ * V ∈ compactSets G := mul_mem_compactSets
      (symmUnitCompactSets_subset_compactSets hK₀_symm)
      (symmUnitCompactSets_subset_compactSets hV.mem_symmUnitCompactSets)
    let M : Set G := Kl * (K₀ * V)⁻¹
    have hM_c : M ∈ compactSets G := mul_mem_compactSets hKl_c (inv_mem_compactSets hK₀V_c)
    have hM_lim : Tendsto
        (fun i ↦ (((mH (closure W)).toReal + 1) / cov.toReal) *
          ((mG (strongFolnerBoundary M (A i))).toReal / (mG (A i)).toReal))
        atTop (𝓝 0) := by
      have h0 := isNetLimit_iff_tendsto.mp (hAb M hM_c)
      have h0r : Tendsto
          (fun i ↦ (mG (strongFolnerBoundary M (A i))).toReal / (mG (A i)).toReal)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      simpa using h0r.const_mul (((mH (closure W)).toReal + 1) / cov.toReal)
    obtain ⟨i₂, hi₂⟩ := eventually_atTop.mp <|
      hM_lim.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨i₀, hi₁₀, hi₂₀⟩ := exists_ge_ge i₁ i₂
    refine ⟨i₀, fun i hi x h ↦ ⟨?_, hupper i (hi₁₀.trans hi) x h⟩⟩
    have hAi := hAp i
    have hmAi_rpos : 0 < (mG (A i)).toReal :=
      ENNReal.toReal_pos hAi.2.ne' hAi.1.measure_lt_top.ne
    have hWh_c := isCompact_closure_mul_singleton hW h
    have hAx_c : IsCompact (A i * {x}) := hAi.1.mul isCompact_singleton
    let B : Set G := strongFolnerBoundary Kl (A i)
    have hB_comp : IsCompact (closure B) :=
      (hKl_c.1.inv.mul hAi.1).closure_of_subset
        (by dsimp only [B]; rw [strongFolnerBoundary_def]; exact inter_subset_left)
    have hKlAx_sub : Kl * (A i * {x}) ⊆ (A i * {x}) ∪ (closure B * {x}) := by
      rw [← union_folnerSymmBoundary_of_one_mem hKl_symm.2.2 (A i * {x})]
      refine union_subset_union_right _ ?_
      calc folnerSymmBoundary Kl (A i * {x})
          ⊆ strongFolnerBoundary Kl (A i * {x}) :=
            folnerSymmBoundary_subset_strongFolnerBoundary_of_one_mem hKl_symm.2.1
              hKl_symm.2.2 (A i * {x})
        _ = B * {x} := strongFolnerBoundary_mul_right Kl (A i) x
        _ ⊆ closure B * {x} := mul_subset_mul_right subset_closure
    have hK₀_clos : K₀ * closure B ⊆ strongFolnerBoundary M (A i) :=
      calc K₀ * closure B
          ⊆ K₀ * (V * B) := mul_subset_mul_left (closure_subset_mul_of_mem_nhds_one hV.2.2 B)
        _ = (K₀ * V) * B := (mul_assoc K₀ V B).symm
        _ ⊆ strongFolnerBoundary M (A i) := mul_strongFolnerBoundary_subset (K₀ * V) Kl (A i)
    have hbd_est : cov * pointMeasure (cutAndProjectSet L (W * {h})) (closure B * {x}) ≤
        (mH (closure W) + 1) * mG (strongFolnerBoundary M (A i)) := by
      have hBx_c : IsCompact (closure B * {x}) := hB_comp.mul isCompact_singleton
      calc cov * pointMeasure (cutAndProjectSet L (W * {h})) (closure B * {x})
          ≤ (mH (closure W) + 1) * mG (K₀ * (closure B * {x})) :=
            (hK₀_est hBx_c h).1.trans (hK₀_est hBx_c h).2
        _ = (mH (closure W) + 1) * mG (K₀ * closure B) := by
            rw [← mul_assoc, measure_mul_singleton_right_eq mG]
        _ ≤ (mH (closure W) + 1) * mG (strongFolnerBoundary M (A i)) :=
            mul_le_mul_right (measure_mono hK₀_clos) _
    have hlow_enn : ENNReal.ofReal c_real * mG (A i) ≤
        cov * pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) +
          (mH (closure W) + 1) * mG (strongFolnerBoundary M (A i)) := by
      calc ENNReal.ofReal c_real * mG (A i)
          = ENNReal.ofReal c_real * mG (A i * {x}) := by
            rw [measure_mul_singleton_right_eq mG]
        _ ≤ cov * pointMeasure (cutAndProjectSet L (W * {h})) (Kl * (A i * {x})) :=
            (hKl_est hAx_c h).1.trans (hKl_est hAx_c h).2
        _ ≤ cov * (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) +
              pointMeasure (cutAndProjectSet L (W * {h})) (closure B * {x})) :=
            mul_le_mul_right
              ((measure_mono hKlAx_sub).trans (measure_union_le _ _)) _
        _ = cov * pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) +
              cov * pointMeasure (cutAndProjectSet L (W * {h})) (closure B * {x}) := mul_add _ _ _
        _ ≤ cov * pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) +
              (mH (closure W) + 1) * mG (strongFolnerBoundary M (A i)) :=
            add_le_add_right hbd_est _
    have hlfWh := hL.isLocallyFiniteSet_cutAndProjectSet hWh_c
    have hpm_lt : pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) < ⊤ :=
      hlfWh.isFiniteMeasureOnCompacts_pointMeasure.lt_top_of_isCompact hAx_c
    have hmBM_lt : mG (strongFolnerBoundary M (A i)) < ⊤ :=
      (measure_mono (by rw [strongFolnerBoundary_def]; exact inter_subset_left)).trans_lt
        (hM_c.1.inv.mul hAi.1).measure_lt_top
    have ht1 : cov * pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x}) ≠ ⊤ :=
      ENNReal.mul_ne_top hcov_lt.ne hpm_lt.ne
    have ht2 : (mH (closure W) + 1) * mG (strongFolnerBoundary M (A i)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hmW_lt.ne, ENNReal.one_ne_top⟩) hmBM_lt.ne
    have hlow_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩) hlow_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
      ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hmW_lt.ne ENNReal.one_ne_top, ENNReal.toReal_one] at hlow_real
    have herr : (((mH (closure W)).toReal + 1) / cov.toReal) *
        ((mG (strongFolnerBoundary M (A i))).toReal / (mG (A i)).toReal) < ε / 2 :=
      hi₂ i (hi₂₀.trans hi)
    have hdiv : L_val - ε / 2 ≤
        (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal / (mG (A i)).toReal +
          (((mH (closure W)).toReal + 1) / cov.toReal) *
            ((mG (strongFolnerBoundary M (A i))).toReal / (mG (A i)).toReal) := by
      have hprod_pos : 0 < cov.toReal * (mG (A i)).toReal := mul_pos hcov_rpos hmAi_rpos
      rw [← mul_le_mul_iff_right₀ hprod_pos]
      refine (show (cov.toReal * (mG (A i)).toReal) * (L_val - ε / 2) ≤
          cov.toReal * (pointMeasure (cutAndProjectSet L (W * {h})) (A i * {x})).toReal +
            ((mH (closure W)).toReal + 1) *
              (mG (strongFolnerBoundary M (A i))).toReal by
        dsimp only [c_real, cov] at hlow_real ⊢; linarith).trans_eq ?_
      field_simp [hcov_rpos.ne', hmAi_rpos.ne']
    linarith

/-- Finite-cardinality (`Set.ncard`) formulation of the uniform Følner-net density bounds for weak
model sets over all $(x, h) \in G \times H$. -/
theorem uniform_folner_ncard_bounds
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W))
    {A : ι → Set G} (hA : IsStrongFolnerNet mG A) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → ∀ (x : G) (h : H),
      (mH (interior W)).toReal / (covolume L (G × H) (mG.prod mH)).toReal - ε ≤
        ((cutAndProjectSet L (W * {h}) ∩ (A i * {x})).ncard : ℝ) / (mG (A i)).toReal ∧
      ((cutAndProjectSet L (W * {h}) ∩ (A i * {x})).ncard : ℝ) / (mG (A i)).toReal ≤
        (mH (closure W)).toReal / (covolume L (G × H) (mG.prod mH)).toReal + ε := by
  obtain ⟨i₀, hi₀⟩ := hL.uniform_folner_pointMeasure_bounds mG mH hW hA hε
  refine ⟨i₀, fun i hi x h ↦ ?_⟩
  rw [← hL.pointMeasure_cutAndProjectSet_toReal_eq_ncard
    (isCompact_closure_mul_singleton hW h) (((isStrongFolnerNet_iff.mp hA).1 i).1.mul
      isCompact_singleton)]
  exact hi₀ i hi x h

/-- Uniform Følner-net convergence for Riemann-measurable windows: when $W \subseteq H$ is
Riemann-measurable (`IsRiemannMeasurableWindow mH W`), the normalized patch counts
$\mathrm{card}(\Lambda_{W h} \cap A_i x) / m_G(A_i)$ converge to
$m_H(W) / \mathrm{covol}(\mathcal{L})$ uniformly in $(x, h) \in G \times H$. -/
theorem uniform_folner_ncard_approx_of_isRiemannMeasurableWindow
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W)
    {A : ι → Set G} (hA : IsStrongFolnerNet mG A) {ε : ℝ} (hε : 0 < ε) :
    ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → ∀ (x : G) (h : H),
      |((cutAndProjectSet L (W * {h}) ∩ (A i * {x})).ncard : ℝ) / (mG (A i)).toReal -
        (mH W).toReal / (covolume L (G × H) (mG.prod mH)).toReal| ≤ ε := by
  obtain ⟨i₀, hi₀⟩ :=
    hL.uniform_folner_ncard_bounds mG mH (isRiemannMeasurableWindow_iff.mp hW).1 hA hε
  refine ⟨i₀, fun i hi x h ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := hi₀ i hi x h
  rw [hW.measure_interior_eq] at hlow
  rw [hW.measure_closure_eq] at hupp
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end RealCountingEstimates

end IsCutAndProjectScheme

end UniformFolnerModelSets

/-! ### 2. Right- and left-uniform mean almost periodicity and symmetric sets -/

section UniformMeanAlmostPeriodicity

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A point set $\Lambda \subseteq G$ is **right-uniformly mean almost periodic** with respect to
$m$ if for every $\varepsilon > 0$ in $(0, \infty]$ there exists a both left- and right-relatively
dense set $T \subseteq G$ such that $L^+_{\Lambda \triangle (\Lambda t)} \le \varepsilon$ for every
$t \in T$. -/
def IsRightUniformlyMeanAlmostPeriodic (m : Measure G) (Λ : Set G) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
    ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ (Λ * {t}))) ≤ ε

/-- Definitional characterization of `IsRightUniformlyMeanAlmostPeriodic`. -/
theorem isRightUniformlyMeanAlmostPeriodic_def (m : Measure G) (Λ : Set G) :
    IsRightUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ (Λ * {t}))) ≤ ε := Iff.rfl

@[simp, grind =]
theorem isRightUniformlyMeanAlmostPeriodic_iff {m : Measure G} {Λ : Set G} :
    IsRightUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ (Λ * {t}))) ≤ ε := Iff.rfl

/-- Characterization of `IsRightUniformlyMeanAlmostPeriodic` quantifying over strictly positive
real numbers $\varepsilon > 0$. -/
theorem isRightUniformlyMeanAlmostPeriodic_iff_real {m : Measure G} {Λ : Set G} :
    IsRightUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ (Λ * {t}))) ≤ ENNReal.ofReal ε := by
  refine ⟨fun h ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε), fun h ε hε ↦ ?_⟩
  let δ : ℝ≥0∞ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_top : δ ≠ ⊤ := (lt_of_le_of_lt (min_le_left 1 ε) ENNReal.one_lt_top).ne
  obtain ⟨T, hTl, hTr, hT⟩ := h δ.toReal (ENNReal.toReal_pos hδ_pos.ne' hδ_top)
  exact ⟨T, hTl, hTr, fun t ht ↦ (hT t ht).trans
    ((ENNReal.ofReal_toReal hδ_top).le.trans (min_le_right 1 ε))⟩

/-- A point set $\Lambda \subseteq G$ is **left-uniformly mean almost periodic** with respect to
$m$ if for every $\varepsilon > 0$ in $(0, \infty]$ there exists a both left- and right-relatively
dense set $T \subseteq G$ such that $L^+_{\Lambda \triangle (t \Lambda)} \le \varepsilon$ for every
$t \in T$. -/
def IsLeftUniformlyMeanAlmostPeriodic (m : Measure G) (Λ : Set G) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
    ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ ({t} * Λ))) ≤ ε

/-- Definitional characterization of `IsLeftUniformlyMeanAlmostPeriodic`. -/
theorem isLeftUniformlyMeanAlmostPeriodic_def (m : Measure G) (Λ : Set G) :
    IsLeftUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ ({t} * Λ))) ≤ ε := Iff.rfl

@[simp, grind =]
theorem isLeftUniformlyMeanAlmostPeriodic_iff {m : Measure G} {Λ : Set G} :
    IsLeftUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ ({t} * Λ))) ≤ ε := Iff.rfl

/-- Characterization of `IsLeftUniformlyMeanAlmostPeriodic` quantifying over strictly positive
real numbers $\varepsilon > 0$. -/
theorem isLeftUniformlyMeanAlmostPeriodic_iff_real {m : Measure G} {Λ : Set G} :
    IsLeftUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ, 0 < ε → ∃ T : Set G, IsLeftRelativelyDense T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ ({t} * Λ))) ≤ ENNReal.ofReal ε := by
  refine ⟨fun h ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε), fun h ε hε ↦ ?_⟩
  let δ : ℝ≥0∞ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_top : δ ≠ ⊤ := (lt_of_le_of_lt (min_le_left 1 ε) ENNReal.one_lt_top).ne
  obtain ⟨T, hTl, hTr, hT⟩ := h δ.toReal (ENNReal.toReal_pos hδ_pos.ne' hδ_top)
  exact ⟨T, hTl, hTr, fun t ht ↦ (hT t ht).trans
    ((ENNReal.ofReal_toReal hδ_top).le.trans (min_le_right 1 ε))⟩

end Defs

section SymmetricReductions

/-- A symmetric subset $T = T^{-1}$ of a topological group is left-relatively dense if and only if
it is right-relatively dense. -/
theorem isLeftRelativelyDense_iff_isRightRelativelyDense_of_inv_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {T : Set G} (hT : T⁻¹ = T) :
    IsLeftRelativelyDense T ↔ IsRightRelativelyDense T := by
  rw [isLeftRelativelyDense_iff_inv, hT]

private lemma isRightRelativelyDense_mono {G : Type*} [Group G] [TopologicalSpace G]
    {T₁ T₂ : Set G} (h : T₁ ⊆ T₂) (h₁ : IsRightRelativelyDense T₁) :
    IsRightRelativelyDense T₂ := by
  obtain ⟨K, hK, hdense⟩ := isRightRelativelyDense_iff.mp h₁
  exact isRightRelativelyDense_iff.mpr
    ⟨K, hK, fun x ↦ (hdense x).mono (inter_subset_inter_left _ h)⟩

private lemma isLeftRelativelyDense_mono {G : Type*} [Group G] [TopologicalSpace G]
    {T₁ T₂ : Set G} (h : T₁ ⊆ T₂) (h₁ : IsLeftRelativelyDense T₁) :
    IsLeftRelativelyDense T₂ := by
  obtain ⟨K, hK, hdense⟩ := isLeftRelativelyDense_iff.mp h₁
  exact isLeftRelativelyDense_iff.mpr
    ⟨K, hK, fun x ↦ (hdense x).mono (inter_subset_inter_left _ h)⟩

private lemma pointMeasure_mul_singleton_eq_rightTranslateMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (S : Set G) (g : G) :
    pointMeasure (S * {g}) = rightTranslateMeasure g (pointMeasure S) := by
  ext A hA
  have hAg_meas : MeasurableSet (A * {g⁻¹}) := by
    have hpre : A * {g⁻¹} = (· * g) ⁻¹' A := by
      ext x
      simp only [mul_singleton, mem_image, mem_preimage]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha,
        fun hx ↦ ⟨x * g, hx, mul_inv_cancel_right x g⟩⟩
    exact hpre ▸ measurable_mul_const g hA
  rw [pointMeasure_apply _ hA, rightTranslateMeasure_apply, pointMeasure_apply _ hAg_meas]
  have himg : (· * g) '' (S ∩ (A * {g⁻¹})) = (S * {g}) ∩ A := by
    ext x
    simp only [mem_image, mem_inter_iff, mul_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, ⟨hsS, a, haA, has⟩, rfl⟩
      exact ⟨⟨s, hsS, rfl⟩, by rw [← has]; simpa [mul_assoc] using haA⟩
    · rintro ⟨⟨s, hsS, rfl⟩, hsgA⟩
      exact ⟨s, ⟨hsS, s * g, hsgA, mul_inv_cancel_right s g⟩, rfl⟩
  rw [← himg, (mul_left_injective g).encard_image]

private lemma pointMeasure_singleton_mul_eq_leftTranslateMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (g : G) (S : Set G) :
    pointMeasure ({g} * S) = leftTranslateMeasure g (pointMeasure S) := by
  ext A hA
  have hAg_meas : MeasurableSet ({g⁻¹} * A) := by
    have hpre : {g⁻¹} * A = (g * ·) ⁻¹' A := by
      ext x
      simp only [singleton_mul, mem_image, mem_preimage]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha,
        fun hx ↦ ⟨g * x, hx, inv_mul_cancel_left g x⟩⟩
    exact hpre ▸ measurable_const_mul g hA
  rw [pointMeasure_apply _ hA, leftTranslateMeasure_apply, pointMeasure_apply _ hAg_meas]
  have himg : (g * ·) '' (S ∩ ({g⁻¹} * A)) = ({g} * S) ∩ A := by
    ext x
    simp only [mem_image, mem_inter_iff, singleton_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, ⟨hsS, a, haA, has⟩, rfl⟩
      exact ⟨⟨s, hsS, rfl⟩, by rw [← has]; simpa [← mul_assoc] using haA⟩
    · rintro ⟨⟨s, hsS, rfl⟩, hgsA⟩
      exact ⟨s, ⟨hsS, g * s, hgsA, inv_mul_cancel_left g s⟩, rfl⟩
  rw [← himg, (mul_right_injective g).encard_image]

private lemma symmDiff_mul_singleton_inv_eq {G : Type*} [Group G] (Λ : Set G) (s : G) :
    Λ ∆ (Λ * {s⁻¹}) = (Λ ∆ (Λ * {s})) * {s⁻¹} := by
  ext x
  simp only [mem_symmDiff, mul_singleton, mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨hxΛ, hxnot⟩ | ⟨⟨a, haΛ, rfl⟩, hxnot⟩)
    · refine ⟨x * s, Or.inr ⟨⟨x, hxΛ, rfl⟩, fun hxs ↦ hxnot ⟨x * s, hxs, by group⟩⟩, by group⟩
    · refine ⟨a, Or.inl ⟨haΛ, fun ⟨b, hbΛ, hba⟩ ↦ hxnot ?_⟩, rfl⟩
      have hb : a * s⁻¹ = b := by rw [← hba]; group
      exact hb ▸ hbΛ
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨hyΛ, hynot⟩ | ⟨⟨a, haΛ, rfl⟩, hynot⟩
    · exact Or.inr ⟨⟨y, hyΛ, rfl⟩, fun hys ↦ hynot ⟨y * s⁻¹, hys, by group⟩⟩
    · refine Or.inl ⟨by simpa [mul_assoc] using haΛ, fun ⟨b, hbΛ, hba⟩ ↦ hynot ?_⟩
      have hb : a * s = b := by
        calc a * s = a * s * s⁻¹ * s := by group
          _ = b * s⁻¹ * s := by rw [← hba]
          _ = b := by group
      exact hb ▸ hbΛ

private lemma symmDiff_singleton_inv_mul_eq {G : Type*} [Group G] (Λ : Set G) (s : G) :
    Λ ∆ ({s⁻¹} * Λ) = {s⁻¹} * (Λ ∆ ({s} * Λ)) := by
  ext x
  simp only [mem_symmDiff, singleton_mul, mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨hxΛ, hxnot⟩ | ⟨⟨a, haΛ, rfl⟩, hxnot⟩)
    · refine ⟨s * x, Or.inr ⟨⟨x, hxΛ, rfl⟩, fun hsx ↦ hxnot ⟨s * x, hsx, by group⟩⟩, by group⟩
    · refine ⟨a, Or.inl ⟨haΛ, fun ⟨b, hbΛ, hba⟩ ↦ hxnot ?_⟩, rfl⟩
      have hb : s⁻¹ * a = b := by rw [← hba]; group
      exact hb ▸ hbΛ
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨hyΛ, hynot⟩ | ⟨⟨a, haΛ, rfl⟩, hynot⟩
    · exact Or.inr ⟨⟨y, hyΛ, rfl⟩, fun hsy ↦ hynot ⟨s⁻¹ * y, hsy, by group⟩⟩
    · refine Or.inl ⟨by simpa [← mul_assoc] using haΛ, fun ⟨b, hbΛ, hba⟩ ↦ hynot ?_⟩
      have hb : s * a = b := by
        calc s * a = s * (s⁻¹ * (s * a)) := by group
          _ = s * (s⁻¹ * b) := by rw [← hba]
          _ = b := by group
      exact hb ▸ hbΛ

/-- Under right-invariance of $m$ (in particular on any unimodular group, or any group carrying a
cut-and-project scheme), `IsRightUniformlyMeanAlmostPeriodic m Λ` is equivalent to the existence of
a symmetric ($T^{-1} = T$) right-relatively dense set of $\varepsilon$-almost periods. -/
theorem isRightUniformlyMeanAlmostPeriodic_iff_exists_symm {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsMulRightInvariant] (Λ : Set G) :
    IsRightUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, T⁻¹ = T ∧ IsRightRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ (Λ * {t}))) ≤ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨T₀, -, hTr, hT₀⟩ := h ε hε
    refine ⟨T₀ ∪ T₀⁻¹, by rw [union_inv, inv_inv, union_comm],
      isRightRelativelyDense_mono subset_union_left hTr, fun t ht ↦ ?_⟩
    rcases ht with ht | ht
    · exact hT₀ t ht
    · obtain ⟨s, hs, rfl⟩ := show ∃ s ∈ T₀, s⁻¹ = t from ⟨t⁻¹, Set.mem_inv.mp ht, inv_inv t⟩
      rw [symmDiff_mul_singleton_inv_eq, pointMeasure_mul_singleton_eq_rightTranslateMeasure,
        upperLeptinDensity_rightTranslateMeasure]
      exact hT₀ s hs
  · obtain ⟨T, hTsymm, hTr, hT⟩ := h ε hε
    exact ⟨T, (isLeftRelativelyDense_iff_isRightRelativelyDense_of_inv_eq hTsymm).mpr hTr,
      hTr, hT⟩

/-- Under left-invariance of $m$, `IsLeftUniformlyMeanAlmostPeriodic m Λ` is equivalent to the
existence of a symmetric ($T^{-1} = T$) left-relatively dense set of $\varepsilon$-almost
periods. -/
theorem isLeftUniformlyMeanAlmostPeriodic_iff_exists_symm {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsMulLeftInvariant] (Λ : Set G) :
    IsLeftUniformlyMeanAlmostPeriodic m Λ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : Set G, T⁻¹ = T ∧ IsLeftRelativelyDense T ∧
        ∀ t ∈ T, upperLeptinDensity m (pointMeasure (Λ ∆ ({t} * Λ))) ≤ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨T₀, hTl, -, hT₀⟩ := h ε hε
    refine ⟨T₀ ∪ T₀⁻¹, by rw [union_inv, inv_inv, union_comm],
      isLeftRelativelyDense_mono subset_union_left hTl, fun t ht ↦ ?_⟩
    rcases ht with ht | ht
    · exact hT₀ t ht
    · obtain ⟨s, hs, rfl⟩ := show ∃ s ∈ T₀, s⁻¹ = t from ⟨t⁻¹, Set.mem_inv.mp ht, inv_inv t⟩
      rw [symmDiff_singleton_inv_mul_eq, pointMeasure_singleton_mul_eq_leftTranslateMeasure,
        upperLeptinDensity_leftTranslateMeasure]
      exact hT₀ s hs
  · obtain ⟨T, hTsymm, hTl, hT⟩ := h ε hε
    exact ⟨T, hTl, (isLeftRelativelyDense_iff_isRightRelativelyDense_of_inv_eq hTsymm).mp hTl, hT⟩

end SymmetricReductions

end UniformMeanAlmostPeriodicity

/-! ### 3. Almost periodicity of regular model sets and Følner-net `P_ε(Λ_W)` -/

section RegularModelSetsAlmostPeriodicity

private lemma symmDiff_mul_singleton_subset_inter {H : Type*} [Group H]
    {W U : Set H} (h1 : (1 : H) ∈ U) {u : H} (hu : u ∈ U) :
    W ∆ (W * {u}) ⊆ (W * U) ∩ (Wᶜ * U) := by
  rintro x (⟨hxW, hxnot⟩ | ⟨⟨w, hwW, b, hb, rfl⟩, hxnot⟩)
  · exact ⟨⟨x, hxW, 1, h1, mul_one x⟩,
      ⟨x * u⁻¹, fun hmem ↦ hxnot ⟨x * u⁻¹, hmem, u, rfl, inv_mul_cancel_right x u⟩,
        u, hu, inv_mul_cancel_right x u⟩⟩
  · rw [mem_singleton_iff.mp hb] at hxnot ⊢
    exact ⟨⟨w, hwW, u, hu, rfl⟩, ⟨w * u, hxnot, 1, h1, mul_one _⟩⟩

private lemma symmDiff_singleton_mul_subset_inter {H : Type*} [Group H]
    {W U : Set H} (h1 : (1 : H) ∈ U) {u : H} (hu : u ∈ U) :
    W ∆ ({u} * W) ⊆ (U * W) ∩ (U * Wᶜ) := by
  rintro x (⟨hxW, hxnot⟩ | ⟨⟨b, hb, w, hwW, rfl⟩, hxnot⟩)
  · exact ⟨⟨1, h1, x, hxW, one_mul x⟩,
      ⟨u, hu, u⁻¹ * x, fun hmem ↦ hxnot ⟨u, rfl, u⁻¹ * x, hmem, mul_inv_cancel_left u x⟩,
        mul_inv_cancel_left u x⟩⟩
  · rw [mem_singleton_iff.mp hb] at hxnot ⊢
    exact ⟨⟨u, hu, w, hwW, rfl⟩, ⟨1, h1, u * w, hxnot, one_mul _⟩⟩

private lemma exists_isCompactSymmNhdsOne_closure_rightBoundary_subset {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    {W O : Set H} (hW : IsCompact (closure W)) (hO : IsOpen O) (hFO : frontier W ⊆ O) :
    ∃ U : Set H, IsCompactSymmNhdsOne U ∧ closure ((W * U) ∩ (Wᶜ * U)) ⊆ O := by
  have hFc : IsCompact (frontier W) :=
    hW.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpt : ∀ p ∈ frontier W, ∃ V : Set H,
      IsCompactSymmNhdsOne V ∧ ({p} * V) * V ⊆ O := fun p hp ↦ by
    have hmem : {u : H | p * u ∈ O} ∈ 𝓝 (1 : H) :=
      (continuous_const_mul p).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by simpa using hFO hp))
    obtain ⟨V, hV, hVV⟩ := exists_isCompactSymmNhdsOne_sq_subset hmem
    refine ⟨V, hV, ?_⟩
    rw [mul_assoc]
    rintro _ ⟨_, rfl, v, hv, rfl⟩
    exact hVV hv
  choose V hV hVV using hpt
  obtain ⟨s, hs⟩ := hFc.elim_finite_subcover
    (fun p : frontier W ↦ {p.1} * interior (V p.1 p.2))
    (fun p ↦ by simpa [singleton_mul] using (Homeomorph.mulLeft p.1).isOpenMap _ isOpen_interior)
    fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨p, rfl, 1,
      mem_interior_iff_mem_nhds.mpr (hV p hp).2.2, mul_one p⟩⟩
  let O₁ : Set H := ⋃ p ∈ s, {p.1} * interior (V p.1 p.2)
  have hO₁_open : IsOpen O₁ := isOpen_biUnion fun p _ ↦ by
    simpa [singleton_mul] using (Homeomorph.mulLeft p.1).isOpenMap _ isOpen_interior
  let U₁ : Set H := ⋂ p ∈ s, V p.1 p.2
  have hU₁_nhds : U₁ ∈ 𝓝 (1 : H) := (biInter_finset_mem s).mpr fun p _ ↦ (hV p.1 p.2).2.2
  have hO₁U₁ : O₁ * U₁ ⊆ O := by
    rintro _ ⟨x, hxO₁, u, huU₁, rfl⟩
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp hxO₁
    exact hVV p.1 p.2 ⟨x, mul_subset_mul_left interior_subset hxp, u, mem_iInter₂.mp huU₁ p hps,
      rfl⟩
  let K₁ : Set H := closure W \ O₁
  have hK₁_comp : IsCompact K₁ := hW.diff hO₁_open
  have hK₁_closed : IsClosed (K₁⁻¹ * closure Wᶜ) :=
    isClosed_closure.mul_left_of_isCompact hK₁_comp.inv
  have h1_not : (1 : H) ∉ K₁⁻¹ * closure Wᶜ := by
    rintro ⟨a, haK₁, b, hbWc, hab⟩
    have ha' : a⁻¹ ∈ K₁ := Set.mem_inv.mp haK₁
    have haeq : a⁻¹ = b := inv_mul_eq_one.mp (by simpa using hab)
    have hfront : a⁻¹ ∈ frontier W := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨ha'.1, haeq ▸ hbWc⟩
    exact ha'.2 (hs hfront)
  have htarget_nhds : U₁ ∩ (K₁⁻¹ * closure Wᶜ)ᶜ ∈ 𝓝 (1 : H) :=
    inter_mem hU₁_nhds (hK₁_closed.isOpen_compl.mem_nhds h1_not)
  obtain ⟨U, hU, hUU⟩ := exists_isCompactSymmNhdsOne_sq_subset htarget_nhds
  refine ⟨U, hU, ?_⟩
  have h1U : (1 : H) ∈ U := mem_of_mem_nhds hU.2.2
  have hUU₁ : U ⊆ U₁ := fun u hu ↦ (hUU ⟨u, hu, 1, h1U, mul_one u⟩).1
  have hclos_prod : IsClosed ((closure W * U) ∩ (closure Wᶜ * U)) :=
    (hW.mul hU.1).isClosed.inter (isClosed_closure.mul_right_of_isCompact hU.1)
  have hsub_clos : closure ((W * U) ∩ (Wᶜ * U)) ⊆ (closure W * U) ∩ (closure Wᶜ * U) :=
    closure_minimal
      (inter_subset_inter (mul_subset_mul_right subset_closure)
        (mul_subset_mul_right subset_closure))
      hclos_prod
  refine hsub_clos.trans ?_
  rintro z ⟨⟨a, haW, u₁, hu₁, rfl⟩, ⟨b, hbWc, u₂, hu₂, hbz⟩⟩
  by_cases haO₁ : a ∈ O₁
  · exact hO₁U₁ ⟨a, haO₁, u₁, hUU₁ hu₁, rfl⟩
  · exfalso
    have haK₁ : a ∈ K₁ := ⟨haW, haO₁⟩
    have hu_mem : u₁ * u₂⁻¹ ∈ U * U := ⟨u₁, hu₁, u₂⁻¹, hU.2.1 ▸ Set.inv_mem_inv.mpr hu₂, rfl⟩
    dsimp only at hbz
    have hab_eq : u₁ * u₂⁻¹ = a⁻¹ * b := by
      calc u₁ * u₂⁻¹ = a⁻¹ * (a * u₁) * u₂⁻¹ := by group
        _ = a⁻¹ * (b * u₂) * u₂⁻¹ := by rw [← hbz]
        _ = a⁻¹ * b := by group
    exact (hUU hu_mem).2 (hab_eq ▸ ⟨a⁻¹, Set.inv_mem_inv.mpr haK₁, b, hbWc, rfl⟩)

namespace IsCutAndProjectScheme

section ShiftInclusion

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {L : Subgroup (G × H)}

/-- For any cut-and-project scheme $(G, H, \mathcal{L})$, any window $W \subseteq H$, any subset
$U \subseteq H$ containing $1$, and any $t \in \Lambda_U$, right-shifting $\Lambda_W$ by $t$ keeps
the symmetric difference inside $\Lambda_{(W U) \cap (W^c U)}$. -/
theorem cutAndProjectSet_symmDiff_mul_singleton_subset (hL : IsCutAndProjectScheme L)
    (W : Set H) {U : Set H} (h1 : (1 : H) ∈ U) {t : G} (ht : t ∈ cutAndProjectSet L U) :
    cutAndProjectSet L W ∆ (cutAndProjectSet L W * {t}) ⊆
      cutAndProjectSet L ((W * U) ∩ (Wᶜ * U)) := by
  obtain ⟨u, huU, htuL⟩ := mem_cutAndProjectSet_iff.mp ht
  rw [cutAndProjectSet_mul_singleton W htuL, ← hL.cutAndProjectSet_symmDiff]
  exact cutAndProjectSet_mono L (symmDiff_mul_singleton_subset_inter h1 huU)

/-- Left-shift counterpart: for any $U \subseteq H$ containing $1$ and any $t \in \Lambda_U$,
$\Lambda_W \triangle (t \Lambda_W) \subseteq \Lambda_{(U W) \cap (U W^c)}$. -/
theorem cutAndProjectSet_symmDiff_singleton_mul_subset (hL : IsCutAndProjectScheme L)
    (W : Set H) {U : Set H} (h1 : (1 : H) ∈ U) {t : G} (ht : t ∈ cutAndProjectSet L U) :
    cutAndProjectSet L W ∆ ({t} * cutAndProjectSet L W) ⊆
      cutAndProjectSet L ((U * W) ∩ (U * Wᶜ)) := by
  obtain ⟨u, huU, htuL⟩ := mem_cutAndProjectSet_iff.mp ht
  rw [singleton_mul_cutAndProjectSet W htuL, ← hL.cutAndProjectSet_symmDiff]
  exact cutAndProjectSet_mono L (symmDiff_singleton_mul_subset_inter h1 huU)

end ShiftInclusion

section SmallBoundaryWindow

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]

/-- For any cut-and-project scheme $(G, H, \mathcal{L})$ and any Riemann-measurable window
$W \subseteq H$, given $\varepsilon > 0$ in $(0, \infty]$ there exists a compact symmetric unit
neighborhood $U \subseteq H$ such that $L^+_{\Lambda_{(W U) \cap (W^c U)}} \le \varepsilon$ and
$\Lambda_W \triangle (\Lambda_W t) \subseteq \Lambda_{(W U) \cap (W^c U)}$ for all
$t \in \Lambda_U$. -/
theorem exists_isCompactSymmNhdsOne_upperLeptinDensity_symmDiff_le
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U : Set H, IsCompactSymmNhdsOne U ∧
      upperLeptinDensity mG (pointMeasure (cutAndProjectSet L ((W * U) ∩ (Wᶜ * U)))) ≤ ε ∧
      ∀ t ∈ cutAndProjectSet L U,
        cutAndProjectSet L W ∆ (cutAndProjectSet L W * {t}) ⊆
          cutAndProjectSet L ((W * U) ∩ (Wᶜ * U)) := by
  obtain ⟨hWc, hWf⟩ := isRiemannMeasurableWindow_iff.mp hW
  have : mH.Regular := hL.regular_right mH
  obtain ⟨hcov_pos, hcov_lt⟩ := hL.covolume_prod_pos_and_lt_top mG mH
  let cov : ℝ≥0∞ := covolume L (G × H) (mG.prod mH)
  have hδ_pos : 0 < min 1 ε * cov := ENNReal.mul_pos (lt_min zero_lt_one hε).ne' hcov_pos.ne'
  obtain ⟨O, hFO, hOo, hO_lt⟩ := Set.exists_isOpen_lt_of_lt (frontier W) (min 1 ε * cov)
    (by rw [hWf]; exact hδ_pos : mH (frontier W) < min 1 ε * cov)
  obtain ⟨U, hU, hU_sub⟩ := exists_isCompactSymmNhdsOne_closure_rightBoundary_subset hWc hOo hFO
  let S : Set H := (W * U) ∩ (Wᶜ * U)
  have hS_comp : IsCompact (closure S) :=
    (hWc.mul hU.1).closure_of_subset
      (inter_subset_left.trans (mul_subset_mul_right subset_closure))
  refine ⟨U, hU, ?_, fun t ht ↦
    hL.cutAndProjectSet_symmDiff_mul_singleton_subset W (mem_of_mem_nhds hU.2.2) ht⟩
  calc upperLeptinDensity mG (pointMeasure (cutAndProjectSet L S))
      ≤ upperLeptinDensity mG (pointMeasure (cutAndProjectSet L (closure S))) :=
        upperLeptinDensity_mono mG (pointMeasure_mono (cutAndProjectSet_mono L subset_closure))
    _ ≤ mH (closure S) / cov := hL.upperLeptinDensity_cutAndProjectSet_closure_le mG mH hS_comp
    _ ≤ mH O / cov := ENNReal.div_le_div_right (measure_mono hU_sub) cov
    _ ≤ (min 1 ε * cov) / cov := ENNReal.div_le_div_right hO_lt.le cov
    _ = min 1 ε := ENNReal.mul_div_cancel_right hcov_pos.ne' hcov_lt.ne
    _ ≤ ε := min_le_right 1 ε

/-- Left-shift counterpart of the small-boundary neighborhood lemma for Riemann-measurable windows
$W \subseteq H$. -/
theorem exists_isCompactSymmNhdsOne_upperLeptinDensity_left_symmDiff_le
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U : Set H, IsCompactSymmNhdsOne U ∧
      upperLeptinDensity mG (pointMeasure (cutAndProjectSet L ((U * W) ∩ (U * Wᶜ)))) ≤ ε ∧
      ∀ t ∈ cutAndProjectSet L U,
        cutAndProjectSet L W ∆ ({t} * cutAndProjectSet L W) ⊆
          cutAndProjectSet L ((U * W) ∩ (U * Wᶜ)) := by
  obtain ⟨hWc, hWf⟩ := isRiemannMeasurableWindow_iff.mp hW
  have : mH.Regular := hL.regular_right mH
  have := hL.isMulRightInvariant_right mH
  have := hL.countable; have := hL.isCocompact
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  have : mH.IsInvInvariant := isInvInvariant_of_isMulRightInvariant_of_sigmaFinite mH
  obtain ⟨hcov_pos, hcov_lt⟩ := hL.covolume_prod_pos_and_lt_top mG mH
  let cov : ℝ≥0∞ := covolume L (G × H) (mG.prod mH)
  have hWinv_c : IsCompact (closure W⁻¹) := by
    have hcl : (closure W)⁻¹ = closure W⁻¹ := by
      simpa [Homeomorph.coe_inv, image_inv_eq_inv] using (Homeomorph.inv H).image_closure W
    exact hcl ▸ hWc.inv
  have hWinv_f : mH (frontier W⁻¹) = 0 := by
    have hfr : (frontier W)⁻¹ = frontier W⁻¹ := by
      simpa [Homeomorph.coe_inv, image_inv_eq_inv] using (Homeomorph.inv H).image_frontier W
    rw [← hfr, measure_inv, hWf]
  have hδ_pos : 0 < min 1 ε * cov := ENNReal.mul_pos (lt_min zero_lt_one hε).ne' hcov_pos.ne'
  obtain ⟨O, hFO, hOo, hO_lt⟩ := Set.exists_isOpen_lt_of_lt (frontier W⁻¹) (min 1 ε * cov)
    (by rw [hWinv_f]; exact hδ_pos)
  obtain ⟨U, hU, hU_sub⟩ :=
    exists_isCompactSymmNhdsOne_closure_rightBoundary_subset hWinv_c hOo hFO
  let S : Set H := (U * W) ∩ (U * Wᶜ)
  have hS_comp : IsCompact (closure S) :=
    (hU.1.mul hWc).closure_of_subset
      (inter_subset_left.trans (mul_subset_mul_left subset_closure))
  have hS_inv : S = ((W⁻¹ * U) ∩ ((W⁻¹)ᶜ * U))⁻¹ := by
    have hcompl : (W⁻¹)ᶜ = (Wᶜ)⁻¹ := by ext y; simp
    rw [hcompl, inter_inv, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, hU.2.1]
  have hclos_inv : closure S ⊆ O⁻¹ := by
    have hcl_eq : closure S = (closure ((W⁻¹ * U) ∩ ((W⁻¹)ᶜ * U)))⁻¹ := by
      rw [hS_inv]
      simpa [Homeomorph.coe_inv, image_inv_eq_inv] using
        ((Homeomorph.inv H).image_closure ((W⁻¹ * U) ∩ ((W⁻¹)ᶜ * U))).symm
    exact hcl_eq ▸ inv_subset_inv.mpr hU_sub
  refine ⟨U, hU, ?_, fun t ht ↦
    hL.cutAndProjectSet_symmDiff_singleton_mul_subset W (mem_of_mem_nhds hU.2.2) ht⟩
  calc upperLeptinDensity mG (pointMeasure (cutAndProjectSet L S))
      ≤ upperLeptinDensity mG (pointMeasure (cutAndProjectSet L (closure S))) :=
        upperLeptinDensity_mono mG (pointMeasure_mono (cutAndProjectSet_mono L subset_closure))
    _ ≤ mH (closure S) / cov := hL.upperLeptinDensity_cutAndProjectSet_closure_le mG mH hS_comp
    _ ≤ mH O⁻¹ / cov := ENNReal.div_le_div_right (measure_mono hclos_inv) cov
    _ = mH O / cov := by rw [measure_inv]
    _ ≤ (min 1 ε * cov) / cov := ENNReal.div_le_div_right hO_lt.le cov
    _ = min 1 ε := ENNReal.mul_div_cancel_right hcov_pos.ne' hcov_lt.ne
    _ ≤ ε := min_le_right 1 ε

/-- For any cut-and-project scheme $(G, H, \mathcal{L})$ and any Riemann-measurable window
$W \subseteq H$, the cut-and-project set $\Lambda_W$ is right-uniformly mean almost periodic. -/
theorem isRightUniformlyMeanAlmostPeriodic_of_isRiemannMeasurableWindow
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W) :
    IsRightUniformlyMeanAlmostPeriodic mG (cutAndProjectSet L W) := by
  intro ε hε
  obtain ⟨U, hU, hdens, hsub⟩ :=
    hL.exists_isCompactSymmNhdsOne_upperLeptinDensity_symmDiff_le mG mH hW hε
  have hintU : (interior U).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hU.2.2⟩
  refine ⟨cutAndProjectSet L U, hL.isLeftRelativelyDense_cutAndProjectSet hintU,
    hL.isRightRelativelyDense_cutAndProjectSet hintU, fun t ht ↦ ?_⟩
  exact (upperLeptinDensity_mono mG (pointMeasure_mono (hsub t ht))).trans hdens

/-- For any cut-and-project scheme $(G, H, \mathcal{L})$ and any Riemann-measurable window
$W \subseteq H$, the cut-and-project set $\Lambda_W$ is left-uniformly mean almost periodic. -/
theorem isLeftUniformlyMeanAlmostPeriodic_of_isRiemannMeasurableWindow
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W) :
    IsLeftUniformlyMeanAlmostPeriodic mG (cutAndProjectSet L W) := by
  intro ε hε
  obtain ⟨U, hU, hdens, hsub⟩ :=
    hL.exists_isCompactSymmNhdsOne_upperLeptinDensity_left_symmDiff_le mG mH hW hε
  have hintU : (interior U).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hU.2.2⟩
  refine ⟨cutAndProjectSet L U, hL.isLeftRelativelyDense_cutAndProjectSet hintU,
    hL.isRightRelativelyDense_cutAndProjectSet hintU, fun t ht ↦ ?_⟩
  exact (upperLeptinDensity_mono mG (pointMeasure_mono (hsub t ht))).trans hdens

end SmallBoundaryWindow

end IsCutAndProjectScheme

section RegularModelSetTheorems

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]

/-- Every regular model set in a locally compact Hausdorff Borel group (in particular, in any
amenable locally compact group) is right-uniformly mean almost periodic. -/
theorem IsRegularModelSet.isRightUniformlyMeanAlmostPeriodic
    (mG : Measure G) [mG.IsHaarMeasure] {mH : Measure H} [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} {Λ : Set G} (hΛ : IsRegularModelSet mH L Λ) :
    IsRightUniformlyMeanAlmostPeriodic mG Λ := by
  obtain ⟨hL, W, hWc, -, hWf, rfl⟩ := isRegularModelSet_iff.mp hΛ
  exact hL.isRightUniformlyMeanAlmostPeriodic_of_isRiemannMeasurableWindow mG mH
    (isRiemannMeasurableWindow_iff.mpr ⟨hWc, hWf⟩)

/-- Every regular model set in a locally compact Hausdorff Borel group is left-uniformly mean
almost periodic. -/
theorem IsRegularModelSet.isLeftUniformlyMeanAlmostPeriodic
    (mG : Measure G) [mG.IsHaarMeasure] {mH : Measure H} [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} {Λ : Set G} (hΛ : IsRegularModelSet mH L Λ) :
    IsLeftUniformlyMeanAlmostPeriodic mG Λ := by
  obtain ⟨hL, W, hWc, -, hWf, rfl⟩ := isRegularModelSet_iff.mp hΛ
  exact hL.isLeftUniformlyMeanAlmostPeriodic_of_isRiemannMeasurableWindow mG mH
    (isRiemannMeasurableWindow_iff.mpr ⟨hWc, hWf⟩)

end RegularModelSetTheorems

section FolnerNetMeanAlmostPeriodicity

/-- The **mean almost periodic set**
$P_\varepsilon(\Lambda) := \{t \in G \mid D^+_{\mathcal{A}}(\delta_{(\Lambda t) \triangle \Lambda})
\le \varepsilon\}$ along an averaging net $A : \iota \to \mathrm{Set}\,G$. -/
def meanAlmostPeriodicSet {G ι : Type*} [Mul G] [MeasurableSpace G] [Preorder ι]
    (mG : Measure G) (A : ι → Set G) (Λ : Set G) (ε : ℝ≥0∞) : Set G :=
  {t : G | upperNetDensity mG (pointMeasure ((Λ * {t}) ∆ Λ)) A ≤ ε}

/-- Definitional equation for `meanAlmostPeriodicSet`. -/
theorem meanAlmostPeriodicSet_def {G ι : Type*} [Mul G] [MeasurableSpace G] [Preorder ι]
    (mG : Measure G) (A : ι → Set G) (Λ : Set G) (ε : ℝ≥0∞) :
    meanAlmostPeriodicSet mG A Λ ε =
      {t : G | upperNetDensity mG (pointMeasure ((Λ * {t}) ∆ Λ)) A ≤ ε} := by rfl

@[simp, grind =]
theorem mem_meanAlmostPeriodicSet_iff {G ι : Type*} [Mul G] [MeasurableSpace G] [Preorder ι]
    {mG : Measure G} {A : ι → Set G} {Λ : Set G} {ε : ℝ≥0∞} {t : G} :
    t ∈ meanAlmostPeriodicSet mG A Λ ε ↔
      upperNetDensity mG (pointMeasure ((Λ * {t}) ∆ Λ)) A ≤ ε := Iff.rfl

section ComparisonAndDenseness

variable {G H ι : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

omit [LocallyCompactSpace G] [T2Space G] in
/-- Along any Følner net on a unimodular topological group, the upper net density
$D^+_{\mathcal{A}}(\nu)$ does not exceed the upper Leptin density $L^+_\nu$. -/
theorem IsFolnerNet.upperNetDensity_le_upperLeptinDensity
    {mG : Measure G} [mG.IsHaarMeasure] [mG.IsMulRightInvariant] (ν : Measure G)
    {A : ι → Set G} (hA : IsFolnerNet mG A) :
    upperNetDensity mG ν A ≤ upperLeptinDensity mG ν :=
  (upperNetDensity_le_upperNetBeurlingDensity mG ν A).trans
    (hA.upperNetBeurlingDensity_le_upperLeptinDensity ν)

omit [T2Space G] [T2Space H] [MeasurableSpace H] [BorelSpace H] in
/-- Along any strong Følner net $A$ on $G$ in a cut-and-project scheme $(G, H, \mathcal{L})$, if
$1 \in U \subseteq H$ and $t \in \Lambda_U$, then the upper net density of
$(\Lambda_W t) \triangle \Lambda_W$ along $A$ is at most $L^+_{\Lambda_{(W U) \cap (W^c U)}}$. -/
theorem IsCutAndProjectScheme.upperNetDensity_symmDiff_cutAndProjectSet_le
    (mG : Measure G) [mG.IsHaarMeasure] {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {A : ι → Set G} (hA : IsStrongFolnerNet mG A) (W : Set H)
    {U : Set H} (h1 : (1 : H) ∈ U) {t : G} (ht : t ∈ cutAndProjectSet L U) :
    upperNetDensity mG (pointMeasure ((cutAndProjectSet L W * {t}) ∆ cutAndProjectSet L W)) A ≤
      upperLeptinDensity mG (pointMeasure (cutAndProjectSet L ((W * U) ∩ (Wᶜ * U)))) := by
  have := hL.isMulRightInvariant_left mG
  calc upperNetDensity mG (pointMeasure ((cutAndProjectSet L W * {t}) ∆ cutAndProjectSet L W)) A
      ≤ upperLeptinDensity mG
          (pointMeasure ((cutAndProjectSet L W * {t}) ∆ cutAndProjectSet L W)) :=
        hA.isFolnerNet.upperNetDensity_le_upperLeptinDensity _
    _ = upperLeptinDensity mG
          (pointMeasure (cutAndProjectSet L W ∆ (cutAndProjectSet L W * {t}))) := by
        rw [symmDiff_comm]
    _ ≤ upperLeptinDensity mG (pointMeasure (cutAndProjectSet L ((W * U) ∩ (Wᶜ * U)))) :=
        upperLeptinDensity_mono mG
          (pointMeasure_mono (hL.cutAndProjectSet_symmDiff_mul_singleton_subset W h1 ht))

/-- For any regular model set $\Lambda \subseteq G$, any strong Følner net $A$ in $G$, and any
$\varepsilon > 0$ in $(0, \infty]$, the mean almost periodic set $P_\varepsilon(\Lambda)$ is both
left- and right-relatively dense in $G$. -/
theorem IsRegularModelSet.isRelativelyDense_meanAlmostPeriodicSet
    (mG : Measure G) [mG.IsHaarMeasure] {mH : Measure H} [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} {Λ : Set G} (hΛ : IsRegularModelSet mH L Λ)
    {A : ι → Set G} (hA : IsStrongFolnerNet mG A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    IsLeftRelativelyDense (meanAlmostPeriodicSet mG A Λ ε) ∧
      IsRightRelativelyDense (meanAlmostPeriodicSet mG A Λ ε) := by
  obtain ⟨hL, W, hWc, -, hWf, rfl⟩ := isRegularModelSet_iff.mp hΛ
  obtain ⟨U, hU, hdens, -⟩ :=
    hL.exists_isCompactSymmNhdsOne_upperLeptinDensity_symmDiff_le mG mH
      (isRiemannMeasurableWindow_iff.mpr ⟨hWc, hWf⟩) hε
  have hintU : (interior U).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hU.2.2⟩
  have hsub : cutAndProjectSet L U ⊆
      meanAlmostPeriodicSet mG A (cutAndProjectSet L W) ε := fun t ht ↦
    mem_meanAlmostPeriodicSet_iff.mpr <|
      (hL.upperNetDensity_symmDiff_cutAndProjectSet_le mG hA W (mem_of_mem_nhds hU.2.2) ht).trans
        hdens
  exact ⟨isLeftRelativelyDense_mono hsub (hL.isLeftRelativelyDense_cutAndProjectSet hintU),
    isRightRelativelyDense_mono hsub (hL.isRightRelativelyDense_cutAndProjectSet hintU)⟩

end ComparisonAndDenseness

end FolnerNetMeanAlmostPeriodicity

end RegularModelSetsAlmostPeriodicity

/-! ### 4. Concrete witness: the silver-mean $\mathbb{Z}[\sqrt{2}]$ regular model set -/

section SilverMeanModelSet

/-- The Minkowski embedding $\mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z}) \to
\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Multiplicative}\,\mathbb{R}$ sending $(a, b)$ to
$(a + b \sqrt{2}, a - b \sqrt{2})$ in additive coordinates. -/
noncomputable def silverMeanEmbedding :
    Multiplicative (ℤ × ℤ) →* Multiplicative ℝ × Multiplicative ℝ where
  toFun p :=
    (Multiplicative.ofAdd (((Multiplicative.toAdd p).1 : ℝ) +
        ((Multiplicative.toAdd p).2 : ℝ) * Real.sqrt 2),
     Multiplicative.ofAdd (((Multiplicative.toAdd p).1 : ℝ) -
        ((Multiplicative.toAdd p).2 : ℝ) * Real.sqrt 2))
  map_one' := by simp
  map_mul' p q := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Prod.fst_add, Prod.snd_add,
      Int.cast_add, ← ofAdd_add] <;> ring_nf

/-- Definitional equation for `silverMeanEmbedding`. -/
theorem silverMeanEmbedding_apply (p : Multiplicative (ℤ × ℤ)) :
    silverMeanEmbedding p =
      (Multiplicative.ofAdd (((Multiplicative.toAdd p).1 : ℝ) +
          ((Multiplicative.toAdd p).2 : ℝ) * Real.sqrt 2),
       Multiplicative.ofAdd (((Multiplicative.toAdd p).1 : ℝ) -
          ((Multiplicative.toAdd p).2 : ℝ) * Real.sqrt 2)) := by rfl

/-- The $\mathbb{Z}[\sqrt{2}]$ diagonal cut-and-project lattice in
$\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Multiplicative}\,\mathbb{R}$. -/
noncomputable def silverMeanLattice : Subgroup (Multiplicative ℝ × Multiplicative ℝ) :=
  silverMeanEmbedding.range

/-- Definitional equation for `silverMeanLattice`. -/
theorem silverMeanLattice_def :
    silverMeanLattice = silverMeanEmbedding.range := by rfl

@[simp, grind =]
theorem mem_silverMeanLattice_iff {p : Multiplicative ℝ × Multiplicative ℝ} :
    p ∈ silverMeanLattice ↔
      ∃ a b : ℤ,
        p = (Multiplicative.ofAdd ((a : ℝ) + (b : ℝ) * Real.sqrt 2),
             Multiplicative.ofAdd ((a : ℝ) - (b : ℝ) * Real.sqrt 2)) := by
  rw [silverMeanLattice_def, MonoidHom.mem_range]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨(Multiplicative.toAdd q).1, (Multiplicative.toAdd q).2, hq.symm⟩,
    fun ⟨a, b, hp⟩ ↦ ⟨Multiplicative.ofAdd (a, b), hp.symm⟩⟩

/-- The compact interval window $[-1, 1]$ inside $\mathrm{Multiplicative}\,\mathbb{R}$. -/
def silverMeanWindow : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Set.Icc (-1 : ℝ) 1

/-- Definitional equation for `silverMeanWindow`. -/
theorem silverMeanWindow_def :
    silverMeanWindow = Multiplicative.ofAdd '' Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_silverMeanWindow_iff {x : Multiplicative ℝ} :
    x ∈ silverMeanWindow ↔ -1 ≤ Multiplicative.toAdd x ∧ Multiplicative.toAdd x ≤ 1 := by
  rw [silverMeanWindow_def, mem_image]
  exact ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ⟨Multiplicative.toAdd x, hx, ofAdd_toAdd x⟩⟩

/-- The concrete silver-mean model set $\Lambda_{[-1, 1]} =
\{a + b \sqrt{2} \mid a, b \in \mathbb{Z},\; a - b \sqrt{2} \in [-1, 1]\}$ inside
$\mathrm{Multiplicative}\,\mathbb{R}$. -/
noncomputable def silverMeanModelSet : Set (Multiplicative ℝ) :=
  cutAndProjectSet silverMeanLattice silverMeanWindow

/-- Definitional equation for `silverMeanModelSet`. -/
theorem silverMeanModelSet_def :
    silverMeanModelSet = cutAndProjectSet silverMeanLattice silverMeanWindow := by rfl

private lemma int_add_sqrt_two_eq_zero_iff {a b : ℤ} :
    (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hb0 : b = 0 := by
    by_contra hb
    have hsqrt : Real.sqrt 2 = (-a : ℤ) / (b : ℤ) := by
      have hbr : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      push_cast
      exact (eq_div_iff hbr).mpr (by linarith)
    exact (irrational_iff_ne_rational (Real.sqrt 2)).mp irrational_sqrt_two (-a) b hb hsqrt
  subst hb0
  simpa using h

private noncomputable def silverMeanShearEquiv :
    Multiplicative ℝ × Multiplicative ℝ ≃ₜ* Multiplicative ℝ × Multiplicative ℝ where
  toFun p :=
    (Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2 * Real.sqrt 2),
     Multiplicative.ofAdd (Multiplicative.toAdd p.1 - Multiplicative.toAdd p.2 * Real.sqrt 2))
  invFun q :=
    (Multiplicative.ofAdd ((Multiplicative.toAdd q.1 + Multiplicative.toAdd q.2) / 2),
     Multiplicative.ofAdd ((Multiplicative.toAdd q.1 - Multiplicative.toAdd q.2) /
       (2 * Real.sqrt 2)))
  left_inv p := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    ext <;> simp only [toAdd_ofAdd] <;> field_simp [h2] <;> ring
  right_inv q := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    ext <;> simp only [toAdd_ofAdd] <;> field_simp [h2] <;> ring
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_ofAdd.comp
        ((continuous_toAdd.comp continuous_fst).add
          ((continuous_toAdd.comp continuous_snd).mul continuous_const))
    · exact continuous_ofAdd.comp
        ((continuous_toAdd.comp continuous_fst).sub
          ((continuous_toAdd.comp continuous_snd).mul continuous_const))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_ofAdd.comp
        (((continuous_toAdd.comp continuous_fst).add
          (continuous_toAdd.comp continuous_snd)).div_const 2)
    · exact continuous_ofAdd.comp
        (((continuous_toAdd.comp continuous_fst).sub
          (continuous_toAdd.comp continuous_snd)).div_const (2 * Real.sqrt 2))
  map_mul' p q := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add] <;> ring_nf

private lemma isUniformLattice_zpowers_ofAdd_one :
    (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))).IsUniformLattice := by
  let Z₁ : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  rw [Subgroup.isUniformLattice_iff_exists_isCompact_coe_mul_eq_univ]
  refine ⟨?_, Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1,
    isCompact_Icc.image continuous_ofAdd, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton_one]
    have hsub : {x : Z₁ | Multiplicative.toAdd x.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)} =
        {(1 : Z₁)} := by
      ext ⟨x, hx⟩
      simp only [mem_ofPred_eq, mem_Ioo, mem_singleton_iff, Subtype.ext_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp [h]; norm_num⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hto : Multiplicative.toAdd x = (k : ℝ) := by
        rw [← hk, ← ofAdd_zsmul, zsmul_one, toAdd_ofAdd]
      rw [hto] at h1 h2
      have hk1 : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk2 : (k : ℝ) < 1 := by linarith
      have hk0 : k = 0 :=
        (by omega : -1 < k ∧ k < 1 → k = 0)
          ⟨Int.cast_lt.mp (by simpa using hk1), Int.cast_lt.mp (by simpa using hk2)⟩
      subst hk0
      simpa using hk.symm
    rw [← hsub]
    exact isOpen_Ioo.preimage (continuous_toAdd.comp continuous_subtype_val)
  · let r : ℝ := Multiplicative.toAdd x
    refine ⟨Multiplicative.ofAdd (⌊r⌋ : ℝ), ?_,
      Multiplicative.ofAdd (r - ⌊r⌋), ⟨r - ⌊r⌋, ⟨sub_nonneg.mpr (Int.floor_le r),
        sub_le_iff_le_add'.mpr (Int.lt_floor_add_one r).le⟩, rfl⟩, ?_⟩
    · exact Subgroup.mem_zpowers_iff.mpr ⟨⌊r⌋, by rw [← ofAdd_zsmul, zsmul_one]⟩
    · dsimp only
      rw [← ofAdd_add, add_sub_cancel, ofAdd_toAdd]

private def realToMultiplicativeHomeomorph : ℝ ≃ₜ Multiplicative ℝ where
  toEquiv := Multiplicative.ofAdd
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd

/-- `silverMeanLattice` forms a genuine cut-and-project scheme in
$\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Multiplicative}\,\mathbb{R}$. -/
theorem isCutAndProjectScheme_silverMeanLattice :
    IsCutAndProjectScheme silverMeanLattice := by
  let Z₁ : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  have : Z₁.IsUniformLattice := isUniformLattice_zpowers_ofAdd_one
  have hmap : (Z₁.prod Z₁).map silverMeanShearEquiv.toMonoidHom = silverMeanLattice := by
    ext p
    rw [Subgroup.mem_map, mem_silverMeanLattice_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      exact ⟨a, b, by simp [silverMeanShearEquiv, ← ofAdd_zsmul]⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨(Multiplicative.ofAdd (1 : ℝ) ^ a, Multiplicative.ofAdd (1 : ℝ) ^ b),
        ⟨Subgroup.zpow_mem_zpowers _ a, Subgroup.zpow_mem_zpowers _ b⟩, ?_⟩
      simp [silverMeanShearEquiv, ← ofAdd_zsmul]
  have : Countable (Multiplicative (ℤ × ℤ)) := Multiplicative.toAdd.injective.countable
  have hcnt : Countable silverMeanLattice := by
    rw [silverMeanLattice_def]
    exact (Set.countable_range silverMeanEmbedding).to_subtype
  have hunif : silverMeanLattice.IsUniformLattice := by
    rw [← hmap]
    exact Subgroup.instIsUniformLatticeMapContinuousMulEquiv silverMeanShearEquiv (Z₁.prod Z₁)
  rw [isCutAndProjectScheme_iff]
  refine ⟨hcnt, hunif, ?_, ?_⟩
  · intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    obtain ⟨a₁, b₁, rfl⟩ := mem_silverMeanLattice_iff.mp hp₁
    obtain ⟨a₂, b₂, rfl⟩ := mem_silverMeanLattice_iff.mp hp₂
    have hfst : (a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 2 = (a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 2 :=
      Multiplicative.ofAdd.injective heq
    have hdiff : ((a₁ - a₂ : ℤ) : ℝ) + ((b₁ - b₂ : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
      push_cast; linarith
    obtain ⟨ha, hb⟩ := int_add_sqrt_two_eq_zero_iff.mp hdiff
    have ha' : a₁ = a₂ := sub_eq_zero.mp ha
    have hb' : b₁ = b₂ := sub_eq_zero.mp hb
    subst ha' hb'
    rfl
  · have hdense_pair : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
    let S_add : AddSubgroup ℝ :=
      { carrier := {r : ℝ | ∃ a b : ℤ, r = (a : ℝ) - (b : ℝ) * Real.sqrt 2}
        add_mem' := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
          ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := fun ⟨a, b, h⟩ ↦ ⟨-a, -b, by rw [h]; push_cast; ring⟩ }
    have hle : AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} ≤ S_add := by
      rw [AddSubgroup.closure_le]
      rintro r (rfl | rfl)
      · exact ⟨0, -1, by simp⟩
      · exact ⟨1, 0, by simp⟩
    have hdense_S : Dense (S_add : Set ℝ) := hdense_pair.mono hle
    have hrange : range (fun x : silverMeanLattice ↦ x.1.2) =
        realToMultiplicativeHomeomorph '' (S_add : Set ℝ) := by
      ext y
      simp only [mem_range, Subtype.exists, mem_silverMeanLattice_iff, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
        exact ⟨(a : ℝ) - (b : ℝ) * Real.sqrt 2, ⟨a, b, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
        exact ⟨(_, _), ⟨a, b, rfl⟩, rfl⟩
    rw [DenseRange, hrange]
    intro y
    rw [← realToMultiplicativeHomeomorph.image_closure]
    exact ⟨Multiplicative.toAdd y, hdense_S _, ofAdd_toAdd y⟩

private lemma map_ofAdd_volume_apply (s : Set (Multiplicative ℝ)) :
    Measure.map Multiplicative.ofAdd (volume : Measure ℝ) s =
      volume (Multiplicative.ofAdd ⁻¹' s) :=
  realToMultiplicativeHomeomorph.toMeasurableEquiv.map_apply s

private lemma isHaarMeasure_map_ofAdd_volume :
    (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)).IsHaarMeasure := by
  let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  have hfin : IsFiniteMeasureOnCompacts m :=
    ⟨fun K hK ↦ by
      rw [map_ofAdd_volume_apply]
      have hpre : Multiplicative.ofAdd ⁻¹' K = Multiplicative.toAdd '' K :=
        Set.ext fun r ↦ ⟨fun hr ↦ ⟨Multiplicative.ofAdd r, hr, toAdd_ofAdd r⟩,
          fun ⟨x, hx, hxr⟩ ↦ hxr ▸ ofAdd_toAdd x ▸ hx⟩
      rw [hpre]
      exact (hK.image continuous_toAdd).measure_lt_top⟩
  have hinv : m.IsMulLeftInvariant :=
    ⟨fun g ↦ by
      rw [Measure.map_map (continuous_const_mul g).measurable continuous_ofAdd.measurable]
      have hcomp : ((g * ·) ∘ Multiplicative.ofAdd) =
          Multiplicative.ofAdd ∘ (Multiplicative.toAdd g + ·) := by
        ext r; simp [ofAdd_add]
      rw [hcomp, ← Measure.map_map continuous_ofAdd.measurable (continuous_const_add _).measurable,
        Measure.IsAddLeftInvariant.map_add_left_eq_self]⟩
  have hopen : m.IsOpenPosMeasure :=
    ⟨fun U hUo hUne ↦ by
      rw [map_ofAdd_volume_apply]
      obtain ⟨x, hx⟩ := hUne
      exact (hUo.preimage continuous_ofAdd).measure_ne_zero volume
        ⟨Multiplicative.toAdd x, by simpa using hx⟩⟩
  exact @Measure.IsHaarMeasure.mk _ _ _ _ m hfin hinv hopen

/-- `silverMeanModelSet` is a regular model set in $\mathrm{Multiplicative}\,\mathbb{R}$ with
respect to the Haar measure `Measure.map Multiplicative.ofAdd volume`. -/
theorem isRegularModelSet_silverMeanModelSet :
    IsRegularModelSet (Measure.map Multiplicative.ofAdd (volume : Measure ℝ))
      silverMeanLattice silverMeanModelSet := by
  have hWc : IsCompact silverMeanWindow := isCompact_Icc.image continuous_ofAdd
  have hint : (interior silverMeanWindow).Nonempty := by
    have heq : interior silverMeanWindow =
        realToMultiplicativeHomeomorph '' interior (Set.Icc (-1 : ℝ) 1) :=
      (realToMultiplicativeHomeomorph.image_interior (Set.Icc (-1 : ℝ) 1)).symm
    rw [heq, interior_Icc]
    exact ⟨realToMultiplicativeHomeomorph 0, 0, by norm_num, rfl⟩
  have hfront : Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
      (frontier silverMeanWindow) = 0 := by
    rw [map_ofAdd_volume_apply]
    have heq : Multiplicative.ofAdd ⁻¹' frontier silverMeanWindow =
        frontier (Set.Icc (-1 : ℝ) 1) := by
      have himg : frontier silverMeanWindow =
          realToMultiplicativeHomeomorph '' frontier (Set.Icc (-1 : ℝ) 1) :=
        (realToMultiplicativeHomeomorph.image_frontier (Set.Icc (-1 : ℝ) 1)).symm
      rw [himg]
      exact realToMultiplicativeHomeomorph.toEquiv.preimage_image _
    rw [heq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Countable.measure_zero ((countable_singleton (1 : ℝ)).insert (-1)) _
  exact isRegularModelSet_iff.mpr ⟨isCutAndProjectScheme_silverMeanLattice, silverMeanWindow,
    by rwa [hWc.isClosed.closure_eq], hint, hfront, silverMeanModelSet_def⟩

/-- `Multiplicative ℝ` is amenable, and `silverMeanModelSet` possesses a strictly positive finite
Leptin density with respect to `Measure.map Multiplicative.ofAdd volume`. -/
theorem hasLeptinDensity_silverMeanModelSet :
    let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
    Amenable (Multiplicative ℝ) ∧
      ∃ d : ℝ≥0∞, 0 < d ∧ d < ⊤ ∧ HasLeptinDensity m (pointMeasure silverMeanModelSet) d := by
  have : Amenable (Multiplicative ℝ) := Amenable.of_commGroup
  let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  have hm : m.IsHaarMeasure := isHaarMeasure_map_ofAdd_volume
  obtain ⟨hL, W, hWc, hint, hWf, hΛeq⟩ :=
    isRegularModelSet_iff.mp isRegularModelSet_silverMeanModelSet
  obtain ⟨hd, hpos, hlt⟩ := hL.hasLeptinDensity_cutAndProjectSet_pos_and_lt_top m m
    (isRiemannMeasurableWindow_iff.mpr ⟨hWc, hWf⟩) hint
  exact ⟨inferInstance, m W / covolume silverMeanLattice _ (m.prod m), hpos, hlt, hΛeq ▸ hd⟩

/-- `silverMeanModelSet` is both right- and left-uniformly mean almost periodic with respect to
`Measure.map Multiplicative.ofAdd volume`. -/
theorem isRightUniformlyMeanAlmostPeriodic_silverMeanModelSet :
    IsRightUniformlyMeanAlmostPeriodic
      (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) silverMeanModelSet ∧
    IsLeftUniformlyMeanAlmostPeriodic
      (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) silverMeanModelSet := by
  let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  have : m.IsHaarMeasure := isHaarMeasure_map_ofAdd_volume
  exact ⟨isRegularModelSet_silverMeanModelSet.isRightUniformlyMeanAlmostPeriodic m,
    isRegularModelSet_silverMeanModelSet.isLeftUniformlyMeanAlmostPeriodic m⟩

/-- Strict aperiodicity of `silverMeanModelSet`: the only exact translational period $p$ satisfying
`silverMeanModelSet * {p} = silverMeanModelSet` is $p = 1$. -/
theorem silverMeanModelSet_mul_singleton_eq_self_iff (p : Multiplicative ℝ) :
    silverMeanModelSet * {p} = silverMeanModelSet ↔ p = 1 := by
  refine ⟨fun hper ↦ ?_, fun hp ↦ by simp [hp]⟩
  have h1_mem : (1 : Multiplicative ℝ) ∈ silverMeanModelSet := by
    rw [silverMeanModelSet_def, mem_cutAndProjectSet_iff]
    exact ⟨1, mem_silverMeanWindow_iff.mpr ⟨by simp, by simp⟩, silverMeanLattice.one_mem⟩
  have hpow_mem : ∀ n : ℕ, p ^ n ∈ silverMeanModelSet := fun n ↦ by
    induction n with
    | zero => simpa using h1_mem
    | succ n ih =>
      rw [pow_succ, ← hper]
      exact ⟨p ^ n, ih, p, rfl, rfl⟩
  obtain ⟨q, -, hpqL⟩ :=
    mem_cutAndProjectSet_iff.mp (silverMeanModelSet_def ▸ pow_one p ▸ hpow_mem 1)
  obtain ⟨a, b, hpq_eq⟩ := mem_silverMeanLattice_iff.mp hpqL
  have hp_eq : p = Multiplicative.ofAdd ((a : ℝ) + (b : ℝ) * Real.sqrt 2) :=
    congrArg Prod.fst hpq_eq
  have hq_eq : q = Multiplicative.ofAdd ((a : ℝ) - (b : ℝ) * Real.sqrt 2) :=
    congrArg Prod.snd hpq_eq
  have hq_zero : (a : ℝ) - (b : ℝ) * Real.sqrt 2 = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |(a : ℝ) - (b : ℝ) * Real.sqrt 2|)
    have hpn_L : (p ^ n, q ^ n) ∈ silverMeanLattice := silverMeanLattice.pow_mem hpqL n
    obtain ⟨q', hq'W, hpn_L'⟩ :=
      mem_cutAndProjectSet_iff.mp (silverMeanModelSet_def ▸ hpow_mem n)
    have hqq' : q ^ n = q' :=
      isCutAndProjectScheme_silverMeanLattice.snd_eq_of_mem hpn_L hpn_L'
    have hq'bound := mem_silverMeanWindow_iff.mp (hqq' ▸ hq'W)
    have htoAdd : Multiplicative.toAdd (q ^ n) = (n : ℝ) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) := by
      simp [hq_eq, toAdd_pow]
    have habs_le : |(n : ℝ) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2)| ≤ 1 :=
      abs_le.mpr (htoAdd ▸ hq'bound)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at habs_le
    have hgt : 1 < (n : ℝ) * |(a : ℝ) - (b : ℝ) * Real.sqrt 2| :=
      (div_lt_iff₀ (abs_pos.mpr hne)).mp hn
    linarith
  have hdiff : (a : ℝ) + ((-b : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast; linarith
  obtain ⟨ha0, hb0⟩ := int_add_sqrt_two_eq_zero_iff.mp hdiff
  have hb0' : b = 0 := neg_eq_zero.mp hb0
  subst ha0 hb0'
  simpa using hp_eq

end SilverMeanModelSet

end Papers.arxiv_2107_04760
