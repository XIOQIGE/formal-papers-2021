module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2110_08099.AgentLocalLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.Hausdorff

/-!
# Section 3, Lemma 3.2 (``): Singular-Locus Dimension & First-Hitting Nullity

This module establishes the geometric and measure-theoretic structure of the iso-rank locus
$\mathcal{S}$ and its singular subsets $\mathcal{S} \setminus \mathcal{S}_r^*$ (all $d \ge 1$) and
$\mathcal{S} \setminus \mathcal{S}_r$ ($d \ge 2$) in Section 3 (`main.tex:862-882`) of
Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`):

1. **Hausdorff dimension $2Nd - 1$ of $\mathcal{S}$ and $2Nd - 2$ of the singular subsets**:
   * `dimH_isIsoRankState_le`, `volume_isIsoRankState_eq_zero`,
     `volume_locallyLipschitz_image_isIsoRankState_eq_zero`
   * `dimH_isoRankSingularExt_le`, `dimH_isoRankSingular_le_of_two_le_dim`
   * `volume_isoRankSingularExt_eq_zero`, `volume_isoRankSingular_eq_zero_of_two_le_dim`
2. **Lemma 3.2 first-hitting nullity (``)**:
   the subset of regular initial data $(X_0, V_0) \in \mathcal{R}$ whose trajectory first
   intersects $\mathcal{S}$ at a singular configuration in $\mathcal{S} \setminus \mathcal{S}_r^*$
   (or $\mathcal{S} \setminus \mathcal{S}_r$ when $d \ge 2$), in the future or in the past, has
   Lebesgue measure zero (`volume_firstHitting_isoRankSingularExt_eq_zero`,
   `volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim`).

## Main declarations

* `finrank_agentState`
* `sqDistDiff`, `contDiff_sqDistDiff`, `fderiv_sqDistDiff_apply`
* `pairCollisionSubspace`, `doubleCollisionSubspace`
* `dimH_isIsoRankState_le`, `volume_isIsoRankState_eq_zero`
* `dimH_isoRankSingularExt_le`, `dimH_isoRankSingular_le_of_two_le_dim`
* `volume_firstHitting_isoRankSingularExt_eq_zero`,
  `volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

private local instance instIsAddHaarMeasureAgentPos (N d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d))) :=
  Measure.pi.isAddHaarMeasure _

private local instance instIsAddHaarMeasureAgentState (N d : ℕ) :
    Measure.IsAddHaarMeasure
      (volume : Measure
        ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))) :=
  Measure.prod.instIsAddHaarMeasure volume volume

section CodimensionTools

/-- Dimension of the $N$-agent phase space $(\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$ equals
$2 N d$. -/
theorem finrank_agentState (N d : ℕ) :
    Module.finrank ℝ
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) =
      2 * N * d := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, finrank_euclideanSpace_fin]
  ring

theorem fderiv_apply_of_hasDerivAt_line {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {z δ : E} {w : F}
    (hd : DifferentiableAt ℝ G z) (hl : HasDerivAt (fun t : ℝ ↦ G (z + t • δ)) w 0) :
    fderiv ℝ G z δ = w := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • δ) δ 0 := by
    simpa [zero_smul, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add z
  have hfd : HasFDerivAt G (fderiv ℝ G z) (z + (0 : ℝ) • δ) := by
    simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ G (z + t • δ)) (fderiv ℝ G z δ) 0 := by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt 0 hfd hline
  exact hcomp.unique hl

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁ + t ^ 2 * c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c₂) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)
  simpa using h1.fun_add h2

theorem surjective_pair_of_triangular {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ × ℝ)
    (h1 : ∃ v₁ : E, ∃ c₁ c₃ : ℝ, c₁ ≠ 0 ∧ L v₁ = (c₁, c₃))
    (h2 : ∃ v₂ : E, ∃ c₂ : ℝ, c₂ ≠ 0 ∧ L v₂ = (0, c₂)) :
    Function.Surjective L := by
  obtain ⟨v₁, c₁, c₃, hc₁, hv₁⟩ := h1
  obtain ⟨v₂, c₂, hc₂, hv₂⟩ := h2
  rintro ⟨y₁, y₂⟩
  refine ⟨(y₁ / c₁) • v₁ + ((y₂ - (y₁ / c₁) * c₃) / c₂) • v₂, ?_⟩
  rw [map_add, map_smul, map_smul, hv₁, hv₂]
  ext <;> dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · field_simp [hc₁]; ring
  · field_simp [hc₁, hc₂]; ring

theorem surjective_pair_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ × ℝ) {v₁ v₂ : E} {a b c m : ℝ}
    (hv₁ : L v₁ = (a, c)) (hv₂ : L v₂ = (b, m)) (hdet : a * m - b * c ≠ 0) :
    Function.Surjective L := by
  rintro ⟨y₁, y₂⟩
  let Δ := a * m - b * c
  refine ⟨((m * y₁ - b * y₂) / Δ) • v₁ + ((-c * y₁ + a * y₂) / Δ) • v₂, ?_⟩
  rw [map_add, map_smul, map_smul, hv₁, hv₂]
  ext <;> dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring

theorem dimH_subspace_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    dimH (V : Set E) ≤ (Module.finrank ℝ V : ℝ≥0∞) := by
  have himg : (V : Set E) = V.subtypeL '' (univ : Set V) := by
    ext x; simp
  rw [himg, ← Real.dimH_univ_eq_finrank V]
  exact V.subtypeL.lipschitzWith.dimH_image_le univ

private lemma dimH_codimTwo_zeroSet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {G : E → ℝ × ℝ}
    (hG : ContDiffOn ℝ 1 G U)
    (hreg : ∀ z ∈ U, G z = 0 → Function.Surjective (fderiv ℝ G z)) :
    dimH {z ∈ U | G z = 0} ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
  obtain ⟨ι, hι, K, φ, s, hdim, hdiff, hZ⟩ :=
    addHaar_codimTwo_zeroSet_countable_charts hU hG hreg
  rw [hZ, dimH_iUnion]
  refine iSup_le fun i ↦ ?_
  calc dimH (φ i '' s i) ≤ dimH (s i) := (hdiff i).dimH_image_le
    _ ≤ dimH (univ : Set (K i)) := dimH_mono (subset_univ _)
    _ = (Module.finrank ℝ (K i) : ℝ≥0∞) := Real.dimH_univ_eq_finrank (K i)
    _ ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by have := hdim i; omega : Module.finrank ℝ (K i) ≤ Module.finrank ℝ E - 2)

private lemma exists_localChart_codimOne_zeroSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U) {z₀ : E} (hz₀U : z₀ ∈ U) {δ₀ : E}
    (hδ₀ : fderiv ℝ f z₀ δ₀ ≠ 0) :
    ∃ (K : Submodule ℝ E) (W : Set E) (φ : K → E) (s : Set K),
      Module.finrank ℝ K + 1 = Module.finrank ℝ E ∧
      IsOpen W ∧ z₀ ∈ W ∧
      DifferentiableOn ℝ φ s ∧
      {z ∈ U | f z = 0} ∩ W = φ '' s := by
  let df : E →L[ℝ] ℝ := fderiv ℝ f z₀
  have hsurj : Function.Surjective df.toLinearMap := fun y ↦
    ⟨(y / df δ₀) • δ₀, by
      change df ((y / df δ₀) • δ₀) = y
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ y hδ₀]⟩
  let K : Submodule ℝ E := LinearMap.ker df.toLinearMap
  have hdim : Module.finrank ℝ K + 1 = Module.finrank ℝ E := by
    have hrk := LinearMap.finrank_range_add_finrank_ker df.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self ℝ] at hrk
    change 1 + Module.finrank ℝ K = Module.finrank ℝ E at hrk
    omega
  obtain ⟨Q, hKQ⟩ := Submodule.exists_isCompl K
  let projK : E →L[ℝ] K := (K.projectionOnto Q hKQ).toContinuousLinearMap
  let Ψ : E → ℝ × K := fun z ↦ (f z, projK z)
  let DΨ : E →L[ℝ] ℝ × K := df.prod projK
  have hbij : Function.Bijective DΨ.toLinearMap := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv ↦ ?_), fun ⟨y, w⟩ ↦ ?_⟩
    · have hvK : v ∈ K := congrArg Prod.fst hv
      have hproj : projK v = ⟨v, hvK⟩ := Submodule.projectionOnto_apply_left hKQ ⟨v, hvK⟩
      exact congrArg Subtype.val (hproj.symm.trans (congrArg Prod.snd hv))
    · obtain ⟨u, hu⟩ := hsurj y
      have hu' : df u = y := hu
      refine ⟨u + ((w : E) - (projK u : E)), Prod.ext ?_ ?_⟩
      · have hwK : df (w : E) = 0 := w.2
        have hpuK : df (projK u : E) = 0 := (projK u).2
        change df (u + ((w : E) - (projK u : E))) = y
        rw [map_add, map_sub, hu', hwK, hpuK, sub_zero, add_zero]
      · have hwP : projK (w : E) = w := Submodule.projectionOnto_apply_left hKQ w
        have hpuP : projK (projK u : E) = projK u :=
          Submodule.projectionOnto_apply_left hKQ (projK u)
        change projK (u + ((w : E) - (projK u : E))) = w
        rw [map_add, map_sub, hwP, hpuP, add_sub_cancel]
  let DΨe : E ≃L[ℝ] ℝ × K :=
    (LinearEquiv.ofBijective DΨ.toLinearMap hbij).toContinuousLinearEquiv
  have hf_cd : ContDiffAt ℝ 1 f z₀ := hf.contDiffAt (hU.mem_nhds hz₀U)
  have hΨ_cd : ContDiffAt ℝ 1 Ψ z₀ := hf_cd.prodMk projK.contDiff.contDiffAt
  have hΨ_fd : HasFDerivAt Ψ (DΨe : E →L[ℝ] ℝ × K) z₀ :=
    (hf_cd.differentiableAt one_ne_zero).hasFDerivAt.prodMk projK.hasFDerivAt
  let e := hΨ_cd.toOpenPartialHomeomorph Ψ hΨ_fd one_ne_zero
  let g : ℝ × K → E := hΨ_cd.localInverse hΨ_fd one_ne_zero
  have hg_cd : ContDiffAt ℝ 1 g (Ψ z₀) := hΨ_cd.to_localInverse hΨ_fd one_ne_zero
  obtain ⟨W₀, hW₀_cd, hW₀_open, hW₀_mem⟩ :=
    _root_.eventually_nhds_iff.mp (hg_cd.eventually (by simp))
  let W : Set E := (e.source ∩ Ψ ⁻¹' W₀) ∩ U
  refine ⟨K, W, fun w ↦ g (0, w),
    {w : K | ((0 : ℝ), w) ∈ W₀ ∧ g (0, w) ∈ {z ∈ U | f z = 0} ∩ W},
    hdim, (e.isOpen_inter_preimage hW₀_open).inter hU,
    ⟨⟨hΨ_cd.mem_toOpenPartialHomeomorph_source hΨ_fd one_ne_zero, hW₀_mem⟩, hz₀U⟩, ?_, ?_⟩
  · intro w hw
    have hdiff_g : DifferentiableAt ℝ g (0, w) :=
      (hW₀_cd (0, w) hw.1).differentiableAt one_ne_zero
    exact (hdiff_g.comp w
      (ContinuousLinearMap.inr ℝ ℝ K).differentiableAt).differentiableWithinAt
  · ext z
    constructor
    · rintro ⟨hzZ, ⟨hz_src, hz_W₀⟩, hzU⟩
      have hleft : g (0, projK z) = z := by
        rw [show ((0 : ℝ), projK z) = Ψ z by simp [Ψ, hzZ.2]]
        exact e.left_inv hz_src
      exact ⟨projK z, ⟨by simpa [Ψ, hzZ.2] using hz_W₀,
        hleft.symm ▸ ⟨hzZ, ⟨hz_src, hz_W₀⟩, hzU⟩⟩, hleft⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw.2

/-- Any regular $C^1$ hypersurface $\{z \in U \mid f(z) = 0\}$ ($df(z) \ne 0$) has Hausdorff
dimension at most $\mathrm{finrank}_{\mathbb{R}}(E) - 1$. -/
private lemma dimH_codimOne_zeroSet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U)
    (hreg : ∀ z ∈ U, f z = 0 → ∃ δ : E, fderiv ℝ f z δ ≠ 0) :
    dimH {z ∈ U | f z = 0} ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let Z : Set E := {z ∈ U | f z = 0}
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · simp [Z, hZ_empty]
  have hchart (p : Z) : ∃ (K : Submodule ℝ E) (W : Set E) (φ : K → E) (s : Set K),
      Module.finrank ℝ K + 1 = Module.finrank ℝ E ∧ IsOpen W ∧ p.1 ∈ W ∧
      DifferentiableOn ℝ φ s ∧ Z ∩ W = φ '' s := by
    obtain ⟨δ₀, hδ₀⟩ := hreg p.1 p.2.1 p.2.2
    exact exists_localChart_codimOne_zeroSet hU hf p.2.1 hδ₀
  choose K W φ s hdim hW_open hp_W hdiff hZW_eq using hchart
  obtain ⟨T, hT_count, hT_union⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  have hT_ne : T.Nonempty := by
    rcases hZ_ne with ⟨z₀, hz₀⟩
    have hz₀_mem : z₀ ∈ ⋃ p : Z, W p := mem_iUnion.mpr ⟨⟨z₀, hz₀⟩, hp_W ⟨z₀, hz₀⟩⟩
    rw [← hT_union, mem_iUnion₂] at hz₀_mem
    rcases hz₀_mem with ⟨p, hpT, _⟩
    exact ⟨p, hpT⟩
  obtain ⟨idx, hidx_surj⟩ := hT_count.exists_surjective hT_ne
  have hZ_eq : Z = ⋃ n : ℕ, φ (idx n).1 '' s (idx n).1 := by
    ext z
    simp only [mem_iUnion]
    constructor
    · intro hz
      have hz_all : z ∈ ⋃ p : Z, W p := mem_iUnion.mpr ⟨⟨z, hz⟩, hp_W ⟨z, hz⟩⟩
      rw [← hT_union, mem_iUnion₂] at hz_all
      rcases hz_all with ⟨p, hpT, hzWp⟩
      obtain ⟨n, hn⟩ := hidx_surj ⟨p, hpT⟩
      have hzn : z ∈ Z ∩ W (idx n).1 := by rw [hn]; exact ⟨hz, hzWp⟩
      rw [hZW_eq (idx n).1] at hzn
      exact ⟨n, hzn⟩
    · rintro ⟨n, hzn⟩
      rw [← hZW_eq (idx n).1] at hzn
      exact hzn.1
  dsimp only [Z] at hZ_eq
  rw [hZ_eq, dimH_iUnion]
  refine iSup_le fun n ↦ ?_
  calc dimH (φ (idx n).1 '' s (idx n).1)
      ≤ dimH (s (idx n).1) := (hdiff (idx n).1).dimH_image_le
    _ ≤ dimH (univ : Set (K (idx n).1)) := dimH_mono (subset_univ _)
    _ = (Module.finrank ℝ (K (idx n).1) : ℝ≥0∞) := Real.dimH_univ_eq_finrank _
    _ ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by have := hdim (idx n).1; omega :
          Module.finrank ℝ (K (idx n).1) ≤ Module.finrank ℝ E - 1)

end CodimensionTools

section PolynomialsAndSubspaces

/-- Smooth squared-distance difference $f_{ijk}(X, V) = \|X_i - X_k\|^2 - \|X_j - X_k\|^2$. -/
def sqDistDiff {N d : ℕ} (i j k : Fin N)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) : ℝ :=
  inner ℝ (z.1 i - z.1 k) (z.1 i - z.1 k) - inner ℝ (z.1 j - z.1 k) (z.1 j - z.1 k)

theorem sqDistDiff_eq_norm_sq {N d : ℕ} (i j k : Fin N)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    sqDistDiff i j k z = ‖z.1 i - z.1 k‖ ^ 2 - ‖z.1 j - z.1 k‖ ^ 2 := by
  rw [sqDistDiff, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem sqDistDiff_eq_zero_iff {N d : ℕ} (i j k : Fin N)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    sqDistDiff i j k z = 0 ↔ dist (z.1 i) (z.1 k) = dist (z.1 j) (z.1 k) := by
  rw [sqDistDiff_eq_norm_sq, sub_eq_zero, ← dist_eq_norm, ← dist_eq_norm]
  constructor
  · intro h
    have h1 : 0 ≤ dist (z.1 i) (z.1 k) := dist_nonneg
    have h2 : 0 ≤ dist (z.1 j) (z.1 k) := dist_nonneg
    nlinarith
  · intro h; rw [h]

private def velPosDiff {N d : ℕ} (i j k : Fin N) (z : AgentState N d) : ℝ :=
  inner ℝ (z.2 i - z.2 k) (z.1 i - z.1 k) - inner ℝ (z.2 j - z.2 k) (z.1 j - z.1 k)

theorem contDiff_sqDistDiff {N d : ℕ} (i j k : Fin N) :
    ContDiff ℝ ⊤ (sqDistDiff (N := N) (d := d) i j k) := by
  let pX (m : Fin N) : AgentState N d →L[ℝ] Space d :=
    (ContinuousLinearMap.proj (R := ℝ) m).comp (ContinuousLinearMap.fst ℝ _ _)
  have hp (m : Fin N) : ContDiff ℝ ⊤ (pX m) := (pX m).contDiff
  exact ((hp i).sub (hp k)).inner ℝ ((hp i).sub (hp k)) |>.sub
    (((hp j).sub (hp k)).inner ℝ ((hp j).sub (hp k)))

private lemma contDiff_velPosDiff {N d : ℕ} (i j k : Fin N) :
    ContDiff ℝ ⊤ (velPosDiff (N := N) (d := d) i j k) := by
  let pX (m : Fin N) : AgentState N d →L[ℝ] Space d :=
    (ContinuousLinearMap.proj (R := ℝ) m).comp (ContinuousLinearMap.fst ℝ _ _)
  let pV (m : Fin N) : AgentState N d →L[ℝ] Space d :=
    (ContinuousLinearMap.proj (R := ℝ) m).comp (ContinuousLinearMap.snd ℝ _ _)
  exact (((pV i).contDiff.sub (pV k).contDiff).inner ℝ
      ((pX i).contDiff.sub (pX k).contDiff)).sub
    (((pV j).contDiff.sub (pV k).contDiff).inner ℝ
      ((pX j).contDiff.sub (pX k).contDiff))

theorem fderiv_sqDistDiff_apply {N d : ℕ} (i j k : Fin N)
    (z δ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    fderiv ℝ (sqDistDiff i j k) z δ =
      2 * inner ℝ (z.1 i - z.1 k) (δ.1 i - δ.1 k) -
        2 * inner ℝ (z.1 j - z.1 k) (δ.1 j - δ.1 k) := by
  refine fderiv_apply_of_hasDerivAt_line
    ((contDiff_sqDistDiff i j k).contDiffAt.differentiableAt (by decide)) ?_
  let u₁ := z.1 i - z.1 k
  let v₁ := δ.1 i - δ.1 k
  let u₂ := z.1 j - z.1 k
  let v₂ := δ.1 j - δ.1 k
  have hpoly (t : ℝ) : sqDistDiff i j k (z + t • δ) =
      (inner ℝ u₁ u₁ - inner ℝ u₂ u₂) +
        t * (2 * inner ℝ u₁ v₁ - 2 * inner ℝ u₂ v₂) +
        t ^ 2 * (inner ℝ v₁ v₁ - inner ℝ v₂ v₂) := by
    have hexp (u v : Space d) : inner ℝ (u + t • v) (u + t • v) =
        inner ℝ u u + t * (2 * inner ℝ u v) + t ^ 2 * inner ℝ v v := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm v u]
      simp only [conj_trivial]
      ring
    have h1 : (z + t • δ).1 i - (z + t • δ).1 k = u₁ + t • v₁ := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, u₁, v₁]
      rw [smul_sub]; abel
    have h2 : (z + t • δ).1 j - (z + t • δ).1 k = u₂ + t • v₂ := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, u₂, v₂]
      rw [smul_sub]; abel
    rw [sqDistDiff, h1, h2, hexp u₁ v₁, hexp u₂ v₂]
    ring
  simp_rw [hpoly]
  exact hasDerivAt_quad_zero _ _ _

private lemma fderiv_velPosDiff_zero_fst_apply {N d : ℕ} (i j k : Fin N)
    (z : AgentState N d) (δV : AgentPos N d) :
    fderiv ℝ (velPosDiff i j k) z (0, δV) =
      inner ℝ (δV i - δV k) (z.1 i - z.1 k) - inner ℝ (δV j - δV k) (z.1 j - z.1 k) := by
  refine fderiv_apply_of_hasDerivAt_line
    ((contDiff_velPosDiff i j k).contDiffAt.differentiableAt (by decide)) ?_
  have hpoly (t : ℝ) : velPosDiff i j k (z + t • ((0 : AgentPos N d), δV)) =
      velPosDiff i j k z +
        t * (inner ℝ (δV i - δV k) (z.1 i - z.1 k) - inner ℝ (δV j - δV k) (z.1 j - z.1 k)) +
        t ^ 2 * 0 := by
    have hX (m : Fin N) : (z + t • ((0 : AgentPos N d), δV)).1 m = z.1 m := by simp
    have hV (a b : Fin N) :
        (z + t • ((0 : AgentPos N d), δV)).2 a - (z + t • ((0 : AgentPos N d), δV)).2 b =
          (z.2 a - z.2 b) + t • (δV a - δV b) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
      rw [smul_sub]; abel
    simp only [velPosDiff, hX, hV, inner_add_left, inner_smul_left, conj_trivial]
    ring
  simp_rw [hpoly]
  exact hasDerivAt_quad_zero _ _ _

/-- Surjectivity of `fderiv ℝ (sqDistDiff i j k, velPosDiff i j k)` at every configuration where
$X_i \ne X_k$ (`i ≠ j`, `i ≠ k`). -/
private lemma surjective_fderiv_isoRankTangency {N d : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) {z : AgentState N d} (hxik : z.1 i ≠ z.1 k) :
    Function.Surjective
      (fderiv ℝ (fun w : AgentState N d ↦ (sqDistDiff i j k w, velPosDiff i j k w)) z) := by
  let G (w : AgentState N d) : ℝ × ℝ := (sqDistDiff i j k w, velPosDiff i j k w)
  have hd1 : DifferentiableAt ℝ (sqDistDiff i j k) z :=
    (contDiff_sqDistDiff i j k).contDiffAt.differentiableAt (by decide)
  have hd2 : DifferentiableAt ℝ (velPosDiff i j k) z :=
    (contDiff_velPosDiff i j k).contDiffAt.differentiableAt (by decide)
  have hfderiv (δ : AgentState N d) :
      fderiv ℝ G z δ = (fderiv ℝ (sqDistDiff i j k) z δ, fderiv ℝ (velPosDiff i j k) z δ) :=
    (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt).fderiv ▸ rfl
  let u : Space d := z.1 i - z.1 k
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxik))
  let e_i : AgentPos N d := Pi.single i u
  have hei_sub_k : e_i i - e_i k = u := by simp [e_i, hik.symm]
  have hei_sub_j : e_i j - e_i k = 0 := by simp [e_i, hij.symm, hik.symm]
  have hv1 : fderiv ℝ G z (e_i, 0) = (2 * ‖u‖ ^ 2, fderiv ℝ (velPosDiff i j k) z (e_i, 0)) := by
    rw [hfderiv]
    congr 1
    rw [fderiv_sqDistDiff_apply]
    dsimp only
    rw [hei_sub_k, hei_sub_j, inner_zero_right, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
  have hv2 : fderiv ℝ G z (0, e_i) = (0, ‖u‖ ^ 2) := by
    rw [hfderiv]
    refine Prod.ext ?_ ?_
    · rw [fderiv_sqDistDiff_apply]; simp
    · rw [fderiv_velPosDiff_zero_fst_apply, hei_sub_k, hei_sub_j, inner_zero_left, sub_zero,
        real_inner_self_eq_norm_sq]
  exact surjective_pair_of_triangular (fderiv ℝ G z).toLinearMap
    ⟨(e_i, 0), 2 * ‖u‖ ^ 2, _, (by positivity), hv1⟩
    ⟨(0, e_i), ‖u‖ ^ 2, hu_pos.ne', hv2⟩

/-- Linear subspace of two-agent spatial collisions $\{z \mid X_a = X_b\}$ (`a ≠ b`), of
codimension $d$. -/
def pairCollisionSubspace {N d : ℕ} (a b : Fin N) :
    Submodule ℝ ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  LinearMap.ker
    ({ toFun := fun z ↦ z.1 a - z.1 b
       map_add' := fun x y ↦ by simp [add_sub_add_comm]
       map_smul' := fun r x ↦ by simp [RingHom.id_apply, smul_sub] } :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d))

theorem mem_pairCollisionSubspace_iff {N d : ℕ} (a b : Fin N)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    z ∈ pairCollisionSubspace a b ↔ z.1 a = z.1 b := by
  simp [pairCollisionSubspace, sub_eq_zero]

theorem finrank_pairCollisionSubspace {N d : ℕ} {a b : Fin N} (hab : a ≠ b) :
    Module.finrank ℝ (pairCollisionSubspace (N := N) (d := d) a b) + d = 2 * N * d := by
  let L : AgentState N d →ₗ[ℝ] Space d :=
    { toFun := fun z ↦ z.1 a - z.1 b
      map_add' := fun x y ↦ by simp [add_sub_add_comm]
      map_smul' := fun r x ↦ by simp [RingHom.id_apply, smul_sub] }
  have hsurj : Function.Surjective L := fun y ↦
    ⟨(Pi.single a y, 0), by simp [L, Pi.single_eq_of_ne hab.symm]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hker : LinearMap.ker L = pairCollisionSubspace (N := N) (d := d) a b := rfl
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, finrank_euclideanSpace_fin,
    finrank_agentState] at hrk
  change d + Module.finrank ℝ (pairCollisionSubspace (N := N) (d := d) a b) = 2 * N * d at hrk
  omega

/-- Linear subspace of double spatial collisions $\{z \mid X_a = X_b \wedge X_c = X_m\}$ for two
distinct unordered pairs $\{a, b\} \ne \{c, m\}$, of codimension $2 d \ge 2$. -/
def doubleCollisionSubspace {N d : ℕ} (a b c m : Fin N) :
    Submodule ℝ ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  LinearMap.ker
    ({ toFun := fun z ↦ (z.1 a - z.1 b, z.1 c - z.1 m)
       map_add' := fun x y ↦ by ext <;> simp [add_sub_add_comm]
       map_smul' := fun r x ↦ by ext <;> simp [RingHom.id_apply, smul_sub] } :
      ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

theorem mem_doubleCollisionSubspace_iff {N d : ℕ} (a b c m : Fin N)
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :
    z ∈ doubleCollisionSubspace a b c m ↔ z.1 a = z.1 b ∧ z.1 c = z.1 m := by
  simp [doubleCollisionSubspace, Prod.ext_iff, sub_eq_zero]

theorem finrank_doubleCollisionSubspace {N d : ℕ} {a b c m : Fin N}
    (hab : a ≠ b) (hcm : c ≠ m) (hne_pair : ¬ ((a = c ∧ b = m) ∨ (a = m ∧ b = c))) :
    Module.finrank ℝ (doubleCollisionSubspace (N := N) (d := d) a b c m) + 2 * d =
      2 * N * d := by
  let L : AgentState N d →ₗ[ℝ] Space d × Space d :=
    { toFun := fun z ↦ (z.1 a - z.1 b, z.1 c - z.1 m)
      map_add' := fun x y ↦ by ext <;> simp [add_sub_add_comm]
      map_smul' := fun r x ↦ by ext <;> simp [RingHom.id_apply, smul_sub] }
  have hsurj : Function.Surjective L := by
    rintro ⟨y₁, y₂⟩
    by_cases hca : c = a ∨ c = b
    · have hm_not : m ≠ a ∧ m ≠ b := by
        rcases hca with rfl | rfl
        · exact ⟨hcm.symm, fun hmb ↦ hne_pair (Or.inl ⟨rfl, hmb.symm⟩)⟩
        · exact ⟨fun hma ↦ hne_pair (Or.inr ⟨hma.symm, rfl⟩), hcm.symm⟩
      let x₀ : AgentPos N d := Pi.single a y₁
      let x₁ : AgentPos N d := x₀ + Pi.single m (x₀ c - y₂)
      refine ⟨(x₁, 0), Prod.ext ?_ ?_⟩
      · simp [L, x₁, x₀, Pi.single_eq_of_ne hab.symm,
          Pi.single_eq_of_ne hm_not.1.symm, Pi.single_eq_of_ne hm_not.2.symm]
      · simp [L, x₁, x₀, Pi.single_eq_of_ne hcm, Pi.single_eq_of_ne hm_not.1, sub_sub_cancel]
    · push Not at hca
      let x₀ : AgentPos N d := Pi.single a y₁
      let x₁ : AgentPos N d := x₀ + Pi.single c (x₀ m + y₂)
      refine ⟨(x₁, 0), Prod.ext ?_ ?_⟩
      · simp [L, x₁, x₀, Pi.single_eq_of_ne hab.symm,
          Pi.single_eq_of_ne hca.1.symm, Pi.single_eq_of_ne hca.2.symm]
      · simp [L, x₁, x₀, Pi.single_eq_of_ne hcm.symm, Pi.single_eq_of_ne hca.1]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hker : LinearMap.ker L = doubleCollisionSubspace (N := N) (d := d) a b c m := rfl
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_prod,
    finrank_euclideanSpace_fin, finrank_agentState] at hrk
  change (d + d) + Module.finrank ℝ (doubleCollisionSubspace (N := N) (d := d) a b c m) =
    2 * N * d at hrk
  omega

/-- Open domain where agents `i, k` and `j, k` are separated. -/
private def sepOpen {N d : ℕ} (i j k : Fin N) : Set (AgentState N d) :=
  {z | z.1 i ≠ z.1 k ∧ z.1 j ≠ z.1 k}

private lemma isOpen_sepOpen {N d : ℕ} (i j k : Fin N) :
    IsOpen (sepOpen (N := N) (d := d) i j k) := by
  have hc (m : Fin N) : Continuous (fun z : AgentState N d ↦ z.1 m) :=
    (continuous_apply m).comp continuous_fst
  exact (isOpen_ne_fun (hc i) (hc k)).inter (isOpen_ne_fun (hc j) (hc k))

end PolynomialsAndSubspaces

section SingularDimensionAndNullity

/-- **Codimension-one Hausdorff dimension bound for $\mathcal{S}$ (`main.tex:862-866`)**: for every
$N \ge 1$ and $d \ge 1$, $\dim_H(\mathcal{S}) \le 2 N d - 1$. -/
theorem dimH_isIsoRankState_le {N d : ℕ} [NeZero N] [NeZero d] :
    dimH {z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isIsoRankState z.1 z.2} ≤ ((2 * N * d - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hN : 1 ≤ N := NeZero.one_le
  have hd : 1 ≤ d := NeZero.one_le
  have hsub : {z : AgentState N d | isIsoRankState z.1 z.2} ⊆
      ⋃ (i : Fin N) (j : Fin N) (k : Fin N),
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          (pairCollisionSubspace (N := N) (d := d) i k : Set (AgentState N d)) ∪
            {z ∈ {w : AgentState N d | w.1 i ≠ w.1 k} | sqDistDiff i j k z = 0}
        else ∅ := by
    rintro z ⟨i, j, k, hij, hik, hjk, hd_eq⟩
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, ?_⟩⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, hik, hjk⟩ h]
    by_cases hxik : z.1 i = z.1 k
    · exact Or.inl ((mem_pairCollisionSubspace_iff i k z).mpr hxik)
    · exact Or.inr ⟨hxik, (sqDistDiff_eq_zero_iff i j k z).mpr hd_eq⟩
  refine (dimH_mono hsub).trans ?_
  simp only [dimH_iUnion]
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
  split_ifs with hijk
  · obtain ⟨hij, hik, _⟩ := hijk
    rw [dimH_union]
    refine max_le ?_ ?_
    · have hfr := finrank_pairCollisionSubspace (N := N) (d := d) hik
      calc dimH (pairCollisionSubspace (N := N) (d := d) i k : Set (AgentState N d))
          ≤ (Module.finrank ℝ (pairCollisionSubspace (N := N) (d := d) i k) : ℝ≥0∞) :=
            dimH_subspace_le _
        _ ≤ ((2 * N * d - 1 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega :
              Module.finrank ℝ (pairCollisionSubspace (N := N) (d := d) i k) ≤ 2 * N * d - 1)
    · have hopen : IsOpen {w : AgentState N d | w.1 i ≠ w.1 k} :=
        isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
          ((continuous_apply k).comp continuous_fst)
      have hdim := dimH_codimOne_zeroSet_le hopen
        ((contDiff_sqDistDiff i j k).of_le le_top).contDiffOn
        fun z hz _ ↦ by
          let u : Space d := z.1 i - z.1 k
          have hu : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
          refine ⟨(Pi.single i u, 0), ?_⟩
          rw [fderiv_sqDistDiff_apply]
          dsimp only
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hij.symm,
            sub_zero, inner_zero_right, mul_zero]
          change 2 * inner ℝ u u ≠ 0
          rw [real_inner_self_eq_norm_sq]
          exact (mul_pos zero_lt_two hu).ne'
      rwa [finrank_agentState] at hdim
  · simp

/-- **Lebesgue nullity of the iso-rank locus $\mathcal{S}$**: for every $d \ge 1$,
$\mathrm{volume}(\mathcal{S}) = 0$. -/
theorem volume_isIsoRankState_eq_zero {N d : ℕ} [NeZero d] :
    volume {z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isIsoRankState z.1 z.2} = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hemp : {z : AgentState 0 d | isIsoRankState z.1 z.2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i
    rw [hemp, measure_empty]
  · have : NeZero N := ⟨hN⟩
    have hN1 : 1 ≤ N := NeZero.one_le
    have hd1 : 1 ≤ d := NeZero.one_le
    have h2Nd : 2 ≤ 2 * N * d := by nlinarith
    refine Measure.addHaar_eq_zero_of_dimH_lt_finrank volume (dimH_isIsoRankState_le.trans_lt ?_)
    rw [finrank_agentState]
    exact_mod_cast (by omega : 2 * N * d - 1 < 2 * N * d)

/-- Any locally Lipschitz map on a subset $U$ of phase space sends $U \cap \mathcal{S}$ to a set of
Lebesgue measure zero. -/
theorem volume_locallyLipschitz_image_isIsoRankState_eq_zero {N d : ℕ} [NeZero N] [NeZero d]
    {U : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))}
    {Ψ : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hlip : ∀ z ∈ U, ∃ C : ℝ≥0, ∃ W ∈ 𝓝[U] z, LipschitzOnWith C Ψ W) :
    volume (Ψ '' {z ∈ U | isIsoRankState z.1 z.2}) = 0 := by
  have hN1 : 1 ≤ N := NeZero.one_le
  have hd1 : 1 ≤ d := NeZero.one_le
  have h2Nd : 2 ≤ 2 * N * d := by nlinarith
  let S_U : Set (AgentState N d) := {z | z ∈ U ∧ isIsoRankState z.1 z.2}
  have himg : dimH (Ψ '' S_U) ≤ dimH S_U :=
    dimH_image_le_of_locally_lipschitzOn fun z (hz : z ∈ S_U) ↦ by
      obtain ⟨C, W, hW, hlipW⟩ := hlip z hz.1
      exact ⟨C, W, nhdsWithin_mono z (fun w (hw : w ∈ S_U) ↦ hw.1) hW, hlipW⟩
  refine Measure.addHaar_eq_zero_of_dimH_lt_finrank volume
    ((himg.trans ((dimH_mono fun z (hz : z ∈ S_U) ↦ hz.2).trans
      dimH_isIsoRankState_le)).trans_lt ?_)
  rw [finrank_agentState]
  exact_mod_cast (by omega : 2 * N * d - 1 < 2 * N * d)

private lemma subset_isoRankSingularExt_pieces {N d : ℕ} :
    {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} ⊆
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          (doubleCollisionSubspace (N := N) (d := d) i k j k : Set (AgentState N d)) ∪
            {z ∈ sepOpen i j k | (sqDistDiff i j k z, velPosDiff i j k z) = 0}
        else ∅ := by
  rintro z ⟨hiso, hnot_ext⟩
  rw [isIsoRankRegularStateExt_iff, not_and] at hnot_ext
  have hbad := hnot_ext hiso
  push Not at hbad
  obtain ⟨i, j, k, hij, hik, hjk, hd, hfail⟩ := hbad
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, ?_⟩⟩⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, hik, hjk⟩ h]
  by_cases hxik : z.1 i = z.1 k
  · left
    rw [SetLike.mem_coe, mem_doubleCollisionSubspace_iff]
    have hdj : dist (z.1 j) (z.1 k) = 0 := by rw [← hd, hxik, dist_self]
    exact ⟨hxik, dist_eq_zero.mp hdj⟩
  · by_cases hxjk : z.1 j = z.1 k
    · left
      rw [SetLike.mem_coe, mem_doubleCollisionSubspace_iff]
      have hdi : dist (z.1 i) (z.1 k) = 0 := by rw [hd, hxjk, dist_self]
      exact ⟨dist_eq_zero.mp hdi, hxjk⟩
    · right
      have hv_eq := hfail hxik hxjk
      refine ⟨⟨hxik, hxjk⟩, Prod.ext ((sqDistDiff_eq_zero_iff i j k z).mpr hd) ?_⟩
      have hd_pos : dist (z.1 j) (z.1 k) ≠ 0 := dist_ne_zero.mpr hxjk
      rw [hd, inner_smul_right, inner_smul_right] at hv_eq
      have h_inner_eq : inner ℝ (z.2 i - z.2 k) (z.1 i - z.1 k) =
          inner ℝ (z.2 j - z.2 k) (z.1 j - z.1 k) :=
        mul_left_cancel₀ (inv_ne_zero hd_pos) hv_eq
      exact sub_eq_zero.mpr h_inner_eq

/-- **Dimension bound in Lemma 3.2 (``, `main.tex:872-873`)**: for every
$N \ge 1$ and $d \ge 1$, the singular iso-rank locus $\mathcal{S} \setminus \mathcal{S}_r^*$ has
Hausdorff dimension at most $2 N d - 2$. -/
theorem dimH_isoRankSingularExt_le {N d : ℕ} [NeZero N] [NeZero d] :
    dimH {z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} ≤
      ((2 * N * d - 2 : ℕ) : ℝ≥0∞) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hd : 1 ≤ d := NeZero.one_le
  refine (dimH_mono subset_isoRankSingularExt_pieces).trans ?_
  simp only [dimH_iUnion]
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
  split_ifs with h
  · obtain ⟨hij, hik, hjk⟩ := h
    rw [dimH_union]
    refine max_le ?_ ?_
    · have hne_p : ¬ ((i = j ∧ k = k) ∨ (i = k ∧ k = j)) := by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hij rfl
        · exact hik rfl
      have hfr := finrank_doubleCollisionSubspace (N := N) (d := d) hik hjk hne_p
      have h2Nd : 2 ≤ 2 * N * d := by nlinarith
      calc dimH (doubleCollisionSubspace (N := N) (d := d) i k j k : Set (AgentState N d))
          ≤ (Module.finrank ℝ (doubleCollisionSubspace (N := N) (d := d) i k j k) : ℝ≥0∞) :=
            dimH_subspace_le _
        _ ≤ ((2 * N * d - 2 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega :
              Module.finrank ℝ (doubleCollisionSubspace (N := N) (d := d) i k j k) ≤ 2 * N * d - 2)
    · have hcd : ContDiffOn ℝ 1
          (fun w : AgentState N d ↦ (sqDistDiff i j k w, velPosDiff i j k w)) (sepOpen i j k) :=
        (((contDiff_sqDistDiff i j k).prodMk (contDiff_velPosDiff i j k)).of_le le_top).contDiffOn
      have hdim := dimH_codimTwo_zeroSet_le (isOpen_sepOpen i j k) hcd
        fun z hz _ ↦ surjective_fderiv_isoRankTangency hij hik hz.1
      rwa [finrank_agentState] at hdim
  · simp

/-- **Literal dimension bound in Lemma 3.2 (``, `main.tex:872-873`) for
$d \ge 2$**: when $2 \le d$, the literal singular iso-rank locus
$\mathcal{S} \setminus \mathcal{S}_r$ has Hausdorff dimension at most $2 N d - 2$. -/
theorem dimH_isoRankSingular_le_of_two_le_dim {N d : ℕ} [NeZero N] (hd2 : 2 ≤ d) :
    dimH {z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2} ≤
      ((2 * N * d - 2 : ℕ) : ℝ≥0∞) := by
  have : NeZero d := ⟨by omega⟩
  have hsub : {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2} ⊆
      {z : AgentState N d | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} ∪
        ⋃ i : Fin N, ⋃ j : Fin N,
          if i ≠ j then (pairCollisionSubspace (N := N) (d := d) i j : Set (AgentState N d))
          else ∅ := by
    rintro z ⟨hiso, hnot_sr⟩
    by_cases hext : isIsoRankRegularStateExt z.1 z.2
    · right
      rw [isIsoRankRegularState_iff_ext_and_pairwise_ne, not_and] at hnot_sr
      have hp := hnot_sr hext
      push Not at hp
      obtain ⟨i, j, _, hij, _, _, _, heq_ij⟩ := hp
      refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      exact (mem_pairCollisionSubspace_iff i j z).mpr heq_ij
    · exact Or.inl ⟨hiso, hext⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union]
  refine max_le dimH_isoRankSingularExt_le ?_
  simp only [dimH_iUnion]
  refine iSup_le fun i ↦ iSup_le fun j ↦ ?_
  split_ifs with hij
  · have hfr := finrank_pairCollisionSubspace (N := N) (d := d) hij
    have h2Nd : 2 ≤ 2 * N * d := by
      have : 1 ≤ N := NeZero.one_le
      nlinarith
    calc dimH (pairCollisionSubspace (N := N) (d := d) i j : Set (AgentState N d))
        ≤ (Module.finrank ℝ (pairCollisionSubspace (N := N) (d := d) i j) : ℝ≥0∞) :=
          dimH_subspace_le _
      _ ≤ ((2 * N * d - 2 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega :
            Module.finrank ℝ (pairCollisionSubspace (N := N) (d := d) i j) ≤ 2 * N * d - 2)
  · simp

/-- Lebesgue measure zero of $\mathcal{S} \setminus \mathcal{S}_r^*$ for all $d \ge 1$. -/
theorem volume_isoRankSingularExt_eq_zero {N d : ℕ} [NeZero N] [NeZero d] :
    volume {z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2} = 0 := by
  refine Measure.addHaar_eq_zero_of_dimH_lt_finrank volume (dimH_isoRankSingularExt_le.trans_lt ?_)
  rw [finrank_agentState]
  have hN : 1 ≤ N := NeZero.one_le
  have hd : 1 ≤ d := NeZero.one_le
  have h2Nd : 2 ≤ 2 * N * d := by nlinarith
  exact_mod_cast (by omega : 2 * N * d - 2 < 2 * N * d)

/-- Lebesgue measure zero of literal $\mathcal{S} \setminus \mathcal{S}_r$ for $2 \le d$. -/
theorem volume_isoRankSingular_eq_zero_of_two_le_dim {N d : ℕ} [NeZero N] (hd2 : 2 ≤ d) :
    volume {z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) |
      isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2} = 0 := by
  refine Measure.addHaar_eq_zero_of_dimH_lt_finrank volume
    ((dimH_isoRankSingular_le_of_two_le_dim hd2).trans_lt ?_)
  rw [finrank_agentState]
  have hN : 1 ≤ N := NeZero.one_le
  have h2Nd : 2 ≤ 2 * N * d := by nlinarith
  exact_mod_cast (by omega : 2 * N * d - 2 < 2 * N * d)

end SingularDimensionAndNullity

section FirstHittingLemma32

/-- Set of regular initial configurations `z₀ ∈ ℛ` whose trajectory hits a target singular set `Z`
at its first future or past exit time from `ℛ`. -/
def hitsSetAtFirstExitFromRegular {N d : ℕ} (K : ℝ → ℝ)
    (Z : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))) :
    Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  {z₀ | isRegularAgentState z₀.1 z₀.2 ∧
    ∃ (a b : ℝ) (X V : ℝ → Fin N → EuclideanSpace ℝ (Fin d)),
      a < 0 ∧ 0 < b ∧ IsAgentTrajectory K (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
      ((∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
          ∃ zStar ∈ Z, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)) ∨
       (∃ t₁ ∈ Ico a 0, (∀ s ∈ Ioc t₁ 0, isRegularAgentState (X s) (V s)) ∧
          ∃ zStar ∈ Z, Tendsto (fun s ↦ (X s, V s)) (𝓝[>] t₁) (𝓝 zStar)))}

private lemma firstExit_eq_exp_neg_smul {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    {z₀ zStar : AgentState N d} {b t₁ : ℝ} {X V : ℝ → AgentPos N d} {a : ℝ}
    (ha : a < 0) (ht₁ : t₁ ∈ Ioc 0 b)
    (htraj : IsAgentTrajectory K (Ioo a b) X V) (hX0 : X 0 = z₀.1) (hV0 : V 0 = z₀.2)
    (hreg_on : ∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s))
    (htend : Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)) :
    ∃ idx : Fin N → Fin N → Fin (N + 1),
      z₀ = NormedSpace.exp
        ((-t₁) • agentLinearFieldCLM (fun i j ↦ K ((idx i j : ℝ) / N))) zStar := by
  have hord_const : ∀ s ∈ Ico 0 t₁, ∀ m j i : Fin N, m ≠ j → m ≠ i → j ≠ i →
      (dist (X s m) (X s i) < dist (X s j) (X s i) ↔
        dist (z₀.1 m) (z₀.1 i) < dist (z₀.1 j) (z₀.1 i)) := by
    intro s hs m j i hmj hmi hji
    let d_fn (u : ℝ) : ℝ := dist (X u m) (X u i) - dist (X u j) (X u i)
    have hsub : Icc 0 s ⊆ Ioo a b := fun u hu ↦
      ⟨ha.trans_le hu.1, hu.2.trans_lt (hs.2.trans_le ht₁.2)⟩
    have hd_cont : ContinuousOn d_fn (Icc 0 s) :=
      (continuous_dist.comp_continuousOn
        (((htraj.1 m).1.mono hsub).prodMk ((htraj.1 i).1.mono hsub))).sub
        (continuous_dist.comp_continuousOn
          (((htraj.1 j).1.mono hsub).prodMk ((htraj.1 i).1.mono hsub)))
    have hd_ne : ∀ u ∈ Icc 0 s, d_fn u ≠ 0 := fun u hu ↦
      sub_ne_zero.mpr (hreg_on u ⟨hu.1, hu.2.trans_lt hs.2⟩ m j i hmj hmi hji)
    have hd0_eq : d_fn 0 = dist (z₀.1 m) (z₀.1 i) - dist (z₀.1 j) (z₀.1 i) := by
      simp [d_fn, hX0]
    rcases lt_or_gt_of_ne (hd_ne 0 ⟨le_rfl, hs.1⟩) with hneg0 | hpos0
    · have hds_neg : d_fn s < 0 := by
        by_contra hge
        push Not at hge
        let S₀ : Set ℝ := {u | u ∈ Icc 0 s ∧ 0 ≤ d_fn u}
        have hS_closed : IsClosed S₀ := isClosed_Icc.isClosed_le continuousOn_const hd_cont
        let u₀ := sInf S₀
        have hu₀_mem : u₀ ∈ S₀ :=
          hS_closed.csInf_mem ⟨s, ⟨hs.1, le_rfl⟩, hge⟩ ⟨0, fun _ h ↦ h.1.1⟩
        have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun heq ↦ by
          rw [← heq] at hu₀_mem; linarith [hu₀_mem.2]
        have hu₀_gt : 0 < d_fn u₀ := lt_of_le_of_ne hu₀_mem.2 (hd_ne u₀ hu₀_mem.1).symm
        obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.continuousWithinAt_iff.mp
          (hd_cont u₀ hu₀_mem.1) (d_fn u₀ / 2) (half_pos hu₀_gt)
        let v : ℝ := max (u₀ / 2) (u₀ - δ / 2)
        have hv_lt : v < u₀ := max_lt (half_lt_self hu₀_pos) (by linarith)
        have hv_Icc : v ∈ Icc 0 s := ⟨(half_pos hu₀_pos).le.trans (le_max_left _ _),
          hv_lt.le.trans hu₀_mem.1.2⟩
        have hv_dist : dist v u₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_lt)]
          have hle : u₀ - δ / 2 ≤ v := le_max_right _ _
          linarith
        have hdv := Real.dist_eq (d_fn v) (d_fn u₀) ▸ hδ_b hv_Icc hv_dist
        have hdv_nn : 0 ≤ d_fn v := by linarith [abs_lt.mp hdv]
        have hv_ge : u₀ ≤ v := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hv_Icc, hdv_nn⟩
        linarith
      exact ⟨fun _ ↦ sub_neg.mp (hd0_eq ▸ hneg0), fun _ ↦ sub_neg.mp hds_neg⟩
    · have hds_pos : 0 < d_fn s := by
        by_contra hle
        push Not at hle
        let S₀ : Set ℝ := {u | u ∈ Icc 0 s ∧ d_fn u ≤ 0}
        have hS_closed : IsClosed S₀ := isClosed_Icc.isClosed_le hd_cont continuousOn_const
        let u₀ := sInf S₀
        have hu₀_mem : u₀ ∈ S₀ :=
          hS_closed.csInf_mem ⟨s, ⟨hs.1, le_rfl⟩, hle⟩ ⟨0, fun _ h ↦ h.1.1⟩
        have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun heq ↦ by
          rw [← heq] at hu₀_mem; linarith [hu₀_mem.2]
        have hu₀_lt : d_fn u₀ < 0 := lt_of_le_of_ne hu₀_mem.2 (hd_ne u₀ hu₀_mem.1)
        obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.continuousWithinAt_iff.mp
          (hd_cont u₀ hu₀_mem.1) (-d_fn u₀ / 2) (by linarith)
        let v : ℝ := max (u₀ / 2) (u₀ - δ / 2)
        have hv_lt : v < u₀ := max_lt (half_lt_self hu₀_pos) (by linarith)
        have hv_Icc : v ∈ Icc 0 s := ⟨(half_pos hu₀_pos).le.trans (le_max_left _ _),
          hv_lt.le.trans hu₀_mem.1.2⟩
        have hv_dist : dist v u₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_lt)]
          have hle_v : u₀ - δ / 2 ≤ v := le_max_right _ _
          linarith
        have hdv := Real.dist_eq (d_fn v) (d_fn u₀) ▸ hδ_b hv_Icc hv_dist
        have hdv_np : d_fn v ≤ 0 := by linarith [abs_lt.mp hdv]
        have hv_ge : u₀ ≤ v := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hv_Icc, hdv_np⟩
        linarith
      exact ⟨fun hlt_s ↦ absurd (sub_pos.mp hds_pos) (not_lt.mpr hlt_s.le),
        fun hlt_0 ↦ absurd (sub_pos.mp (hd0_eq ▸ hpos0)) (not_lt.mpr hlt_0.le)⟩
  let idx (i j : Fin N) : Fin (N + 1) :=
    ⟨(Finset.univ.filter fun m : Fin N ↦ dist (z₀.1 m) (z₀.1 i) ≤ dist (z₀.1 j) (z₀.1 i)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let w_idx : Fin N → Fin N → ℝ := fun i j ↦ K ((idx i j : ℝ) / N)
  have hw_eq_on : ∀ s ∈ Ioo 0 t₁,
      HasDerivAt (fun u ↦ (X u, V u)) (agentLinearFieldCLM w_idx (X s, V s)) s := by
    intro s hs
    have hs_int : s ∈ interior (Ioo a b) := by
      rw [interior_Ioo]; exact ⟨ha.trans hs.1, hs.2.trans_le ht₁.2⟩
    have hreg_s := hreg_on s ⟨hs.1.le, hs.2⟩
    refine (hasDerivAt_pi.mpr fun i ↦ htraj.2.1 i s hs_int).prodMk
      (hasDerivAt_pi.mpr fun i ↦ ?_)
    have hd_v := htraj.hasDerivAt_vel_of_isRegularAgentState hs_int hreg_s i
    dsimp only at hd_v
    rw [← resolvedAgentVelField_eq_topCuckerSmaleField_of_isRegularAgentState K hreg_s 1 i] at hd_v
    refine hd_v.congr_deriv ?_
    change resolvedAgentVelField K (X s) (V s) 1 i =
      ((agentLinearFieldCLM w_idx) (X s, V s)).2 i
    rw [resolvedAgentVelField_def, agentLinearFieldCLM_apply]
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · congr 1
      simp only [resolvedWeightMatrix_def,
        resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg_s,
        rankMass_empiricalMeasureOfFintype, dist_comm (X s i) (X s j), w_idx, idx]
      congr 4; ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hmi : m = i
      · subst hmi; simp [dist_nonneg]
      · by_cases hmj : m = j
        · subst hmj; simp
        · have hiff := hord_const s ⟨hs.1.le, hs.2⟩ m j i hmj hmi hji
          have hne_s := hreg_s m j i hmj hmi hji
          have hne_0 : dist (z₀.1 m) (z₀.1 i) ≠ dist (z₀.1 j) (z₀.1 i) :=
            hX0 ▸ hreg_on 0 ⟨le_rfl, ht₁.1⟩ m j i hmj hmi hji
          exact ⟨fun hle ↦ (hiff.mp (lt_of_le_of_ne hle hne_s)).le,
            fun hle ↦ (hiff.mpr (lt_of_le_of_ne hle hne_0)).le⟩
  have hexp_on : ∀ s ∈ Ioo 0 t₁,
      (X s, V s) = NormedSpace.exp (s • agentLinearFieldCLM w_idx) z₀ := by
    intro s hs
    have hsub_s : Icc 0 s ⊆ Ioo a b := fun u hu ↦
      ⟨ha.trans_le hu.1, hu.2.trans_lt (hs.2.trans_le ht₁.2)⟩
    have hc_s : ContinuousOn (fun u ↦ (X u, V u)) (Icc 0 s) :=
      ((continuousOn_pi.mpr fun i ↦ (htraj.1 i).1).prodMk
        (continuousOn_pi.mpr fun i ↦ (htraj.1 i).2)).mono hsub_s
    have heq := eq_exp_smul_of_const_weights_Icc hs.1.le hc_s
      (fun u hu ↦ hw_eq_on u ⟨hu.1, hu.2.trans hs.2⟩) s ⟨hs.1.le, le_rfl⟩
    simpa [sub_zero, hX0, hV0] using heq
  have : (𝓝[<] t₁).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hexp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • agentLinearFieldCLM w_idx) z₀) :=
    Differentiable.continuous fun s ↦
      (hasDerivAt_exp_smul_apply (agentLinearFieldCLM w_idx) z₀ s).differentiableAt
  have hzStar_eq : zStar = NormedSpace.exp (t₁ • agentLinearFieldCLM w_idx) z₀ :=
    tendsto_nhds_unique htend
      (((hexp_cont.tendsto t₁).mono_left nhdsWithin_le_nhds).congr'
        (Filter.Eventually.mono (Ioo_mem_nhdsLT ht₁.1) fun s hs ↦ (hexp_on s hs).symm))
  refine ⟨idx, ?_⟩
  rw [hzStar_eq]
  dsimp only [w_idx]
  rw [neg_smul, exp_neg_apply_exp_apply]

private lemma tendsto_neg_nhdsLT_nhdsGT (t₁ : ℝ) :
    Tendsto (fun s : ℝ ↦ -s) (𝓝[<] (-t₁)) (𝓝[>] t₁) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℝ ↦ -s) ?_ ?_
  · have hc : Tendsto (fun s : ℝ ↦ -s) (𝓝 (-t₁)) (𝓝 (- -t₁)) := continuous_neg.tendsto (-t₁)
    rw [neg_neg] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < -t₁)
    exact lt_neg.mp hs

/-- **Lemma 3.2 First-Hitting Theorem (``, `main.tex:868-874`, all
$d \ge 1$)**: the subset of initial configurations $(X_0, V_0) \in \mathcal{R}$ whose trajectory, at
a first exit time from $\mathcal{R}$ in the future or in the past, hits $\mathcal{S} \setminus
\mathcal{S}_r^*$, has Lebesgue measure zero. -/
theorem volume_firstHitting_isoRankSingularExt_eq_zero {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ) :
    volume (hitsSetAtFirstExitFromRegular (N := N) (d := d) K
      {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}) = 0 := by
  classical
  have hN : 1 ≤ N := NeZero.one_le
  have hd : 1 ≤ d := NeZero.one_le
  let Z_ext : Set (AgentState N d) :=
    {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}
  have hfuture_null (K' : ℝ → ℝ) :
      volume {z₀ : AgentState N d | isRegularAgentState z₀.1 z₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory K' (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_ext, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} = 0 := by
    let Φ_idx (idx : Fin N → Fin N → Fin (N + 1)) (p : ℝ × AgentState N d) : AgentState N d :=
      NormedSpace.exp (p.1 • agentLinearFieldCLM (fun i j ↦ K' ((idx i j : ℝ) / N))) p.2
    have hΦ_diff (idx : Fin N → Fin N → Fin (N + 1)) : Differentiable ℝ (Φ_idx idx) :=
      fun p ↦ (hasStrictFDerivAt_exp_smul_apply _ p.1 p.2).hasFDerivAt.differentiableAt
    have hsub : {z₀ : AgentState N d | isRegularAgentState z₀.1 z₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory K' (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_ext, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} ⊆
        ⋃ (idx : Fin N → Fin N → Fin (N + 1)) (i : Fin N) (j : Fin N) (k : Fin N),
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then
            {y | ∃ t ∈ univ, ∃ z ∈ doubleCollisionSubspace (N := N) (d := d) i k j k,
              y = Φ_idx idx (t, z)} ∪
              {y | ∃ t ∈ univ, ∃ z ∈ {z ∈ sepOpen i j k |
                (sqDistDiff i j k z, velPosDiff i j k z) = 0}, y = Φ_idx idx (t, z)}
          else ∅ := by
      rintro z₀ ⟨_, a, b, X, V, ha, _, htraj, hX0, hV0, t₁, ht₁, hreg_on, zStar, hzZ, htend⟩
      obtain ⟨idx, rfl⟩ := firstExit_eq_exp_neg_smul K' ha ht₁ htraj hX0 hV0 hreg_on htend
      have hp := subset_isoRankSingularExt_pieces hzZ
      simp only [mem_iUnion] at hp ⊢
      obtain ⟨i, j, k, hijk_mem⟩ := hp
      refine ⟨idx, i, j, k, ?_⟩
      split_ifs at hijk_mem ⊢ with hijk
      · rcases hijk_mem with hcol | htan
        · exact Or.inl ⟨-t₁, trivial, zStar, hcol, rfl⟩
        · exact Or.inr ⟨-t₁, trivial, zStar, htan, rfl⟩
      · exact hijk_mem
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun idx ↦ measure_iUnion_null fun i ↦
      measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦ ?_
    split_ifs with hijk
    · obtain ⟨hij, hik, hjk⟩ := hijk
      refine measure_union_null ?_ ?_
      · have hne_p : ¬ ((i = j ∧ k = k) ∨ (i = k ∧ k = j)) := by
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact hij rfl
          · exact hik rfl
        have hfr := finrank_doubleCollisionSubspace (N := N) (d := d) hik hjk hne_p
        exact addHaar_flow_hitting_subspace_eq_zero volume
          (by rw [finrank_agentState]; nlinarith) (hΦ_diff idx).differentiableOn
      · have hcd : ContDiffOn ℝ 1
            (fun w : AgentState N d ↦ (sqDistDiff i j k w, velPosDiff i j k w)) (sepOpen i j k) :=
          (((contDiff_sqDistDiff i j k).prodMk
            (contDiff_velPosDiff i j k)).of_le le_top).contDiffOn
        exact addHaar_flow_hitting_codimTwo_zeroSet_eq_zero volume (isOpen_sepOpen i j k) hcd
          (fun z hz _ ↦ surjective_fderiv_isoRankTangency hij hik hz.1)
          (hΦ_diff idx).differentiableOn
    · simp
  let negVelCLE : AgentState N d ≃L[ℝ] AgentState N d :=
    (ContinuousLinearEquiv.refl ℝ (AgentPos N d)).prodCongr
      (ContinuousLinearEquiv.neg ℝ : AgentPos N d ≃L[ℝ] AgentPos N d)
  have hsub_both : hitsSetAtFirstExitFromRegular K Z_ext ⊆
      {z₀ : AgentState N d | isRegularAgentState z₀.1 z₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory K (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_ext, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} ∪
      negVelCLE '' {w₀ : AgentState N d | isRegularAgentState w₀.1 w₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory (-K) (Ioo a b) X V ∧ X 0 = w₀.1 ∧ V 0 = w₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_ext, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} := by
    rintro z₀ ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0, hfut | hpast⟩
    · exact Or.inl ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0, hfut⟩
    · obtain ⟨t₁, ht₁, hreg_on, zStar, hzZ, htend⟩ := hpast
      right
      refine ⟨negVelCLE z₀, ⟨hreg₀, -b, -a, fun s ↦ X (-s), fun s ↦ -V (-s),
        neg_lt_zero.mpr hb, neg_pos.mpr ha, htraj.time_rev,
        by simpa [negVelCLE] using hX0, by simpa [negVelCLE] using congrArg Neg.neg hV0,
        -t₁, ⟨neg_pos.mpr ht₁.2, neg_le_neg ht₁.1⟩,
        fun s hs ↦ hreg_on (-s) ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩,
        negVelCLE zStar, ?_, ?_⟩, by simp [negVelCLE]⟩
      · obtain ⟨hiso, hnot⟩ := hzZ
        refine ⟨hiso, fun hext_neg ↦ hnot ?_⟩
        rw [isIsoRankRegularStateExt_iff] at hext_neg ⊢
        refine ⟨hiso, fun i j k hij hik hjk hd_z ↦ ?_⟩
        obtain ⟨h1, h2, h3⟩ := hext_neg.2 i j k hij hik hjk hd_z
        change inner ℝ (-zStar.2 i - -zStar.2 k)
            ((dist (zStar.1 i) (zStar.1 k))⁻¹ • (zStar.1 i - zStar.1 k)) ≠
          inner ℝ (-zStar.2 j - -zStar.2 k)
            ((dist (zStar.1 j) (zStar.1 k))⁻¹ • (zStar.1 j - zStar.1 k)) at h3
        have hsub_n (p q : Fin N) : -zStar.2 p - -zStar.2 q = -(zStar.2 p - zStar.2 q) := by abel
        rw [hsub_n i k, hsub_n j k, inner_neg_left, inner_neg_left, neg_inj.ne] at h3
        exact ⟨h1, h2, h3⟩
      · exact (negVelCLE.continuous.tendsto zStar).comp
          (htend.comp (tendsto_neg_nhdsLT_nhdsGT t₁))
  refine measure_mono_null hsub_both (measure_union_null (hfuture_null K) ?_)
  rw [Measure.addHaar_image_continuousLinearEquiv, hfuture_null (-K), mul_zero]

/-- **Literal Lemma 3.2 First-Hitting Theorem (``) for $d \ge 2$**: when
$2 \le d$, the subset of initial configurations $(X_0, V_0) \in \mathcal{R}$ whose trajectory first
exits $\mathcal{R}$ in the future or past at $\mathcal{S} \setminus \mathcal{S}_r$ has Lebesgue
measure zero. -/
theorem volume_firstHitting_isoRankSingular_eq_zero_of_two_le_dim {N d : ℕ} [NeZero N]
    (hd2 : 2 ≤ d) (K : ℝ → ℝ) :
    volume (hitsSetAtFirstExitFromRegular (N := N) (d := d) K
      {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2}) = 0 := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hN : 1 ≤ N := NeZero.one_le
  let Z_sr : Set (AgentState N d) :=
    {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularState z.1 z.2}
  let Z_ext : Set (AgentState N d) :=
    {z | isIsoRankState z.1 z.2 ∧ ¬ isIsoRankRegularStateExt z.1 z.2}
  let Z_col : Set (AgentState N d) :=
    ⋃ (i : Fin N) (j : Fin N),
      if i ≠ j then (pairCollisionSubspace (N := N) (d := d) i j : Set (AgentState N d)) else ∅
  have hsub_union : hitsSetAtFirstExitFromRegular K Z_sr ⊆
      hitsSetAtFirstExitFromRegular K Z_ext ∪ hitsSetAtFirstExitFromRegular K Z_col := by
    rintro z₀ ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0, hhit⟩
    have hsplit (zStar : AgentState N d) (hz : zStar ∈ Z_sr) :
        zStar ∈ Z_ext ∨ zStar ∈ Z_col := by
      by_cases hext : isIsoRankRegularStateExt zStar.1 zStar.2
      · right
        obtain ⟨_, hnot_sr⟩ := hz
        rw [isIsoRankRegularState_iff_ext_and_pairwise_ne, not_and] at hnot_sr
        have hp := hnot_sr hext
        push Not at hp
        obtain ⟨i, j, _, hij, _, _, _, heq⟩ := hp
        refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
        exact (mem_pairCollisionSubspace_iff i j zStar).mpr heq
      · exact Or.inl ⟨hz.1, hext⟩
    rcases hhit with ⟨t₁, ht₁, hreg_on, zStar, hz, htend⟩ | ⟨t₁, ht₁, hreg_on, zStar, hz, htend⟩
    · rcases hsplit zStar hz with h1 | h2
      · exact Or.inl ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0,
          Or.inl ⟨t₁, ht₁, hreg_on, zStar, h1, htend⟩⟩
      · exact Or.inr ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0,
          Or.inl ⟨t₁, ht₁, hreg_on, zStar, h2, htend⟩⟩
    · rcases hsplit zStar hz with h1 | h2
      · exact Or.inl ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0,
          Or.inr ⟨t₁, ht₁, hreg_on, zStar, h1, htend⟩⟩
      · exact Or.inr ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0,
          Or.inr ⟨t₁, ht₁, hreg_on, zStar, h2, htend⟩⟩
  refine measure_mono_null hsub_union
    (measure_union_null (volume_firstHitting_isoRankSingularExt_eq_zero K) ?_)
  have hcol_fut (K' : ℝ → ℝ) :
      volume {z₀ : AgentState N d | isRegularAgentState z₀.1 z₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory K' (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_col, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} = 0 := by
    let Φ_idx (idx : Fin N → Fin N → Fin (N + 1)) (p : ℝ × AgentState N d) : AgentState N d :=
      NormedSpace.exp (p.1 • agentLinearFieldCLM (fun i j ↦ K' ((idx i j : ℝ) / N))) p.2
    have hΦ_diff (idx : Fin N → Fin N → Fin (N + 1)) : Differentiable ℝ (Φ_idx idx) :=
      fun p ↦ (hasStrictFDerivAt_exp_smul_apply _ p.1 p.2).hasFDerivAt.differentiableAt
    have hsub : {z₀ : AgentState N d | isRegularAgentState z₀.1 z₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory K' (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_col, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} ⊆
        ⋃ (idx : Fin N → Fin N → Fin (N + 1)) (i : Fin N) (j : Fin N),
          if i ≠ j then
            {y | ∃ t ∈ univ, ∃ z ∈ pairCollisionSubspace (N := N) (d := d) i j,
              y = Φ_idx idx (t, z)}
          else ∅ := by
      rintro z₀ ⟨_, a, b, X, V, ha, _, htraj, hX0, hV0, t₁, ht₁, hreg_on, zStar, hzC, htend⟩
      obtain ⟨idx, rfl⟩ := firstExit_eq_exp_neg_smul K' ha ht₁ htraj hX0 hV0 hreg_on htend
      simp only [Z_col, mem_iUnion] at hzC ⊢
      obtain ⟨i, j, hij_mem⟩ := hzC
      refine ⟨idx, i, j, ?_⟩
      split_ifs at hij_mem ⊢ with hij
      · exact ⟨-t₁, trivial, zStar, hij_mem, rfl⟩
      · exact hij_mem
    refine measure_mono_null hsub (measure_iUnion_null fun idx ↦
      measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_)
    split_ifs with hij
    · have hfr := finrank_pairCollisionSubspace (N := N) (d := d) hij
      exact addHaar_flow_hitting_subspace_eq_zero volume
        (by rw [finrank_agentState]; linarith [hfr, hd2]) (hΦ_diff idx).differentiableOn
    · simp
  let negVelCLE : AgentState N d ≃L[ℝ] AgentState N d :=
    (ContinuousLinearEquiv.refl ℝ (AgentPos N d)).prodCongr
      (ContinuousLinearEquiv.neg ℝ : AgentPos N d ≃L[ℝ] AgentPos N d)
  have hsub_both : hitsSetAtFirstExitFromRegular K Z_col ⊆
      {z₀ : AgentState N d | isRegularAgentState z₀.1 z₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory K (Ioo a b) X V ∧ X 0 = z₀.1 ∧ V 0 = z₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_col, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} ∪
      negVelCLE '' {w₀ : AgentState N d | isRegularAgentState w₀.1 w₀.2 ∧
        ∃ (a b : ℝ) (X V : ℝ → AgentPos N d),
          a < 0 ∧ 0 < b ∧ IsAgentTrajectory (-K) (Ioo a b) X V ∧ X 0 = w₀.1 ∧ V 0 = w₀.2 ∧
          ∃ t₁ ∈ Ioc 0 b, (∀ s ∈ Ico 0 t₁, isRegularAgentState (X s) (V s)) ∧
            ∃ zStar ∈ Z_col, Tendsto (fun s ↦ (X s, V s)) (𝓝[<] t₁) (𝓝 zStar)} := by
    rintro z₀ ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0, hfut | hpast⟩
    · exact Or.inl ⟨hreg₀, a, b, X, V, ha, hb, htraj, hX0, hV0, hfut⟩
    · obtain ⟨t₁, ht₁, hreg_on, zStar, hzC, htend⟩ := hpast
      right
      have hzC_neg : negVelCLE zStar ∈ Z_col := by
        simp only [Z_col, mem_iUnion] at hzC ⊢
        obtain ⟨i, j, hm⟩ := hzC
        refine ⟨i, j, ?_⟩
        split_ifs at hm ⊢ with hij
        · rw [SetLike.mem_coe, mem_pairCollisionSubspace_iff] at hm ⊢; exact hm
        · exact hm
      refine ⟨negVelCLE z₀, ⟨hreg₀, -b, -a, fun s ↦ X (-s), fun s ↦ -V (-s),
        neg_lt_zero.mpr hb, neg_pos.mpr ha, htraj.time_rev,
        by simpa [negVelCLE] using hX0, by simpa [negVelCLE] using congrArg Neg.neg hV0,
        -t₁, ⟨neg_pos.mpr ht₁.2, neg_le_neg ht₁.1⟩,
        fun s hs ↦ hreg_on (-s) ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩,
        negVelCLE zStar, hzC_neg,
        (negVelCLE.continuous.tendsto zStar).comp
          (htend.comp (tendsto_neg_nhdsLT_nhdsGT t₁))⟩, by simp [negVelCLE]⟩
  refine measure_mono_null hsub_both (measure_union_null (hcol_fut K) ?_)
  rw [Measure.addHaar_image_continuousLinearEquiv, hcol_fut (-K), mul_zero]

end FirstHittingLemma32

end Papers.arxiv_2110_08099
end
