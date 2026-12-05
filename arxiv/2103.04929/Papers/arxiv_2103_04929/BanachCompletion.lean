module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Ghaani Farashahi, "Banach Convolution
   Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups",
   arXiv:2103.04929, https://arxiv.org/abs/2103.04929. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.NormalQuotientL1
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_2103_04929.ConvolutionAction

import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Banach Completion of Covariant Function Spaces (`arXiv:2103.04929`, Section 4, Part 2a)

This module formalizes the `C_c(X, ℂ) → L^p(X, μ)` dense embedding, the Banach space completion
`L^p_ξ(G, N)` of `(𝒞_ξ(G, N), ‖·‖_{(p)})`, and the canonical identifications for trivial characters
and compact normal subgroups from Section 4 (`main.tex` lines 180–183 and 349–357) of Arash Ghaani
Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant Functions of Characters of
Normal Subgroups"* (`arXiv:2103.04929v1`), under standard Lean axioms.

## Main declarations

- `ccToLp`, `denseRange_ccToLp`: canonical dense linear embedding `C_c(X, ℂ) →ₗ[ℂ] Lp ℂ q μ`.
- `CovariantLp`, `ofCovariantPreLp`, `ofCovariantSpace`: Banach completion `L^p_ξ(G, N)` and its
  dense isometric inclusion from `𝒞_ξ(G, N)`.
- `trivialCharLpEquiv`: isometric Banach isomorphism `L^p_1(G, N) ≃ₗᵢ[ℂ] L^p(G ⧸ N)` when `ξ = 1`.
- `covariantLpToLpOfIsCompact`, `isClosed_range_covariantLpToLpOfIsCompact`,
  `covariantLpToLpIsometryOfIsCompact`: closed-range embedding into `L^p(G)` for compact `N ◁ G`.

## Source correspondence

- `main.tex` (`arXiv:2103.04929v1`, Sections 2 and 4):
  - `main.tex:180–183`: `ccToLp`, `norm_ccToLp`, `denseRange_ccToLp`, `exists_ccToLp_norm_sub_lt`.
  - `main.tex:349–350`: `CovariantLp`, `ofCovariantPreLp`, `ofCovariantSpace`,
    `denseRange_ofCovariantSpace`.
  - `main.tex:351–354` (Remark ``): `trivialCharLpEquiv`,
    `trivialCharLpEquiv_ofCovariantSpace`.
  - `main.tex:355–357` (Remark ``): `covariantLpToLpOfIsCompact`,
    `norm_covariantLpToLpOfIsCompact`, `isClosed_range_covariantLpToLpOfIsCompact`,
    `covariantLpToLpIsometryOfIsCompact`.

## Formalization Notes

None (uses the repaired compact-subgroup scaling exponent from `prop_NC_norm_p`; see
`README.md#formalization-notes`).
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

/-! ### Auxiliary instances and `C_c(X, ℂ) →ₗ[ℂ] Lp ℂ q μ` dense embedding -/

section Helpers

private lemma t2Space_quotient_of_isClosed'' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

/-- Scoped `Fact ((1 : ℝ) ≤ 1)` instance for `CovariantLp ... 1`. -/
scoped instance instFactOneLeOneReal : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- Scoped `Fact (1 ≤ ENNReal.ofReal p)` instance derived from `Fact (1 ≤ p)`. -/
scoped instance instFactOneLeOfReal (p : ℝ) [hp : Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩

/-- Scoped regularity instance on `G ⧸ N` for `normalQuotientHaar`. -/
scoped instance instRegularNormalQuotientHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) [MeasurableSpace (G ⧸ N)]
    [BorelSpace (G ⧸ N)] (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] :
    (normalQuotientHaar hN μG μN).Regular :=
  normalQuotientHaar_regular hN μG μN

private lemma ker_le_of_norm_le {E₀ E F : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f₀ : E₀ →ₗ[ℂ] F} {i : E₀ →ₗ[ℂ] E} {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) :
    LinearMap.ker i ≤ LinearMap.ker f₀ := fun x hx ↦
  norm_le_zero_iff.mp <| (hf₀ x).trans (by rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero])

private noncomputable def denseRangeCLM {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) {C : ℝ}
    (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) : LinearMap.range i →L[ℂ] F :=
  (((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le hf₀)).comp
    i.quotKerEquivRange.symm.toLinearMap).mkContinuous C fun ⟨y, x, hxy⟩ ↦ by
      have hval : ((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le hf₀))
          (i.quotKerEquivRange.symm ⟨y, x, hxy⟩) = f₀ x := by
        have hq : i.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨y, x, hxy⟩ := Subtype.ext hxy
        rw [← hq, LinearEquiv.symm_apply_apply]; rfl
      simpa [LinearMap.comp_apply, hval, ← hxy] using hf₀ x

private lemma denseRangeCLM_apply {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) {C : ℝ}
    (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) (x : E₀) :
    denseRangeCLM f₀ i hf₀ ⟨i x, x, rfl⟩ = f₀ x := by
  change ((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le hf₀))
    (i.quotKerEquivRange.symm ⟨i x, x, rfl⟩) = f₀ x
  have hq : i.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨i x, x, rfl⟩ := Subtype.ext rfl
  rw [← hq, LinearEquiv.symm_apply_apply]; rfl

private lemma denseRange_subtypeL {E₀ E : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {i : E₀ →ₗ[ℂ] E} (hd : DenseRange i) :
    DenseRange (LinearMap.range i).subtypeL := by
  have hr : Set.range (LinearMap.range i).subtypeL = Set.range i := by
    ext y; simp
  rw [DenseRange, hr]; exact hd

private noncomputable def extendDenseOfNorm {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) : E →L[ℂ] F :=
  let g₀ : LinearMap.range i →L[ℂ] F := denseRangeCLM f₀ i hf₀
  let e : LinearMap.range i →L[ℂ] E := (LinearMap.range i).subtypeL
  let he_ui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let he_dense : DenseRange e := denseRange_subtypeL hd
  let h_cont : Continuous ((he_ui.isDenseInducing he_dense).extend g₀) :=
    (uniformContinuous_uniformly_extend he_ui he_dense g₀.uniformContinuous).continuous
  let h_eq := uniformly_extend_of_ind he_ui he_dense g₀.uniformContinuous
  { toFun := (he_ui.isDenseInducing he_dense).extend g₀
    map_add' := he_dense.induction_on₂
      (isClosed_eq (h_cont.comp continuous_add)
        ((h_cont.comp continuous_fst).add (h_cont.comp continuous_snd)))
      fun u v ↦ by simp only [h_eq, ← e.map_add, g₀.map_add]
    map_smul' := fun c b ↦ he_dense.induction_on b
      (isClosed_eq (h_cont.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp h_cont))
      fun u ↦ by rw [← map_smul]; simp only [h_eq, RingHom.id_apply, g₀.map_smul]
    cont := h_cont }

private lemma extendDenseOfNorm_eq {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) (x : E₀) :
    extendDenseOfNorm f₀ i hd hf₀ (i x) = f₀ x := by
  let g₀ : LinearMap.range i →L[ℂ] F := denseRangeCLM f₀ i hf₀
  let e : LinearMap.range i →L[ℂ] E := (LinearMap.range i).subtypeL
  let he_ui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let he_dense : DenseRange e := denseRange_subtypeL hd
  have h_eq := uniformly_extend_of_ind he_ui he_dense g₀.uniformContinuous ⟨i x, x, rfl⟩
  change (he_ui.isDenseInducing he_dense).extend g₀ (e ⟨i x, x, rfl⟩) = f₀ x
  rw [h_eq]; exact denseRangeCLM_apply f₀ i hf₀ x

end Helpers

section CcToLp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Canonical `ℂ`-linear embedding of `C_c(X, ℂ)` into `Lp ℂ q μ` for a locally finite measure `μ`
on `X`. -/
noncomputable def ccToLp (q : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    C_c(X, ℂ) →ₗ[ℂ] Lp ℂ q μ where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp (f : X → ℂ)
  map_add' f g := by
    let hf : MemLp (f : X → ℂ) q μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
    let hg : MemLp (g : X → ℂ) q μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    let hfg : MemLp ((f + g : C_c(X, ℂ)) : X → ℂ) q μ :=
      (f + g).continuous.memLp_of_hasCompactSupport (f + g).hasCompactSupport
    exact (MemLp.toLp_congr hfg (hf.add hg) (Eventually.of_forall fun _ ↦ rfl)).trans
      (MemLp.toLp_add hf hg)
  map_smul' c f := by
    rw [RingHom.id_apply]
    let hf : MemLp (f : X → ℂ) q μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
    let hcf : MemLp ((c • f : C_c(X, ℂ)) : X → ℂ) q μ :=
      (c • f).continuous.memLp_of_hasCompactSupport (c • f).hasCompactSupport
    refine Lp.ext ?_
    filter_upwards [hcf.coeFn_toLp, hf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp (f : X → ℂ))]
      with x hx_cf hx_f hx_smul
    rw [hx_cf, hx_smul, Pi.smul_apply, hx_f, coe_smul, Pi.smul_apply]

/-- Pointwise almost-everywhere agreement of `ccToLp q μ f` with `f`. -/
theorem coeFn_ccToLp (q : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℂ)) :
    (ccToLp q μ f : X → ℂ) =ᵐ[μ] f :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).coeFn_toLp

/-- Norm of `ccToLp q μ f` in `Lp ℂ q μ` equals `(eLpNorm f q μ).toReal`. -/
theorem norm_ccToLp (q : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℂ)) :
    ‖ccToLp q μ f‖ = (eLpNorm (f : X → ℂ) q μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_ccToLp q μ f)]

/-- Norm of `ccToLp 1 μ f` in `Lp ℂ 1 μ` equals `∫ x, ‖f x‖ ∂μ`. -/
theorem norm_ccToLp_one (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : C_c(X, ℂ)) :
    ‖ccToLp 1 μ f‖ = ∫ x : X, ‖(f : X → ℂ) x‖ ∂μ := by
  have hf_int : Integrable (f : X → ℂ) μ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [norm_ccToLp, eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf_int.aestronglyMeasurable]

/-- Density of `C_c(Y, ℂ)` in `Lp ℂ q μ` (`1 ≤ q < ∞`) for a regular Borel measure on a locally
compact Hausdorff space. -/
theorem denseRange_ccToLp {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (μ : Measure Y)
    [μ.Regular] : DenseRange (ccToLp q μ) := by
  refine (Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) hq).mono ?_
  rintro u ⟨f, hfc, hfs, huf⟩
  refine ⟨⟨⟨f, hfc⟩, hfs⟩, Lp.ext ?_⟩
  exact (coeFn_ccToLp q μ ⟨⟨f, hfc⟩, hfs⟩).trans huf.symm

/-- Rapid `C_c` approximation in `Lp ℂ q μ` on a locally compact Hausdorff space. -/
theorem exists_ccToLp_norm_sub_lt {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (μ : Measure Y) [μ.Regular] (u : Lp ℂ q μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C_c(Y, ℂ), ‖ccToLp q μ f - u‖ < ε := by
  obtain ⟨f, hv⟩ := Metric.denseRange_iff.mp (denseRange_ccToLp q hq μ) u ε hε
  rw [dist_comm, dist_eq_norm] at hv
  exact ⟨f, hv⟩

end CcToLp

/-! ### The Banach completion `CovariantLp` (`L^p_ξ(G, N)`) and canonical embeddings -/

section Completion

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

/-- The Banach space `L^p_ξ(G, N)` defined as the uniform completion of the normed linear space
`CovariantPreLp hN μG μN ξ p` (`(𝒞_ξ(G, N), ‖·‖_{(p)})`) for `1 ≤ p < ∞`. -/
abbrev CovariantLp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    Type _ :=
  UniformSpace.Completion (CovariantPreLp hN μG μN ξ p)

/-- Canonical `ℂ`-linear isometric embedding of `CovariantPreLp hN μG μN ξ p` into its Banach
completion `CovariantLp hN μG μN ξ p`. -/
noncomputable def ofCovariantPreLp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    CovariantPreLp hN μG μN ξ p →ₗᵢ[ℂ] CovariantLp hN μG μN ξ p :=
  UniformSpace.Completion.toComplₗᵢ

/-- Canonical `ℂ`-linear embedding of `𝒞_ξ(G, N)` into `CovariantLp hN μG μN ξ p`. -/
noncomputable def ofCovariantSpace (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    CovariantSpace G N ξ →ₗ[ℂ] CovariantLp hN μG μN ξ p where
  toFun ψ := ofCovariantPreLp hN μG μN ξ p ⟨ψ⟩
  map_add' ψ₁ ψ₂ := (ofCovariantPreLp hN μG μN ξ p).map_add ⟨ψ₁⟩ ⟨ψ₂⟩
  map_smul' c ψ := (ofCovariantPreLp hN μG μN ξ p).map_smul c ⟨ψ⟩

/-- Evaluation of `ofCovariantSpace` via `ofCovariantPreLp`. -/
theorem ofCovariantSpace_apply (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (ψ : CovariantSpace G N ξ) :
    ofCovariantSpace hN μG μN ξ p ψ = ofCovariantPreLp hN μG μN ξ p ⟨ψ⟩ := by rfl

/-- The completion norm on `ofCovariantSpace hN μG μN ξ p ψ` equals `covariantLpNorm hN μG μN p ψ`.
-/
@[simp] theorem norm_ofCovariantSpace (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (ψ : CovariantSpace G N ξ) :
    ‖ofCovariantSpace hN μG μN ξ p ψ‖ = covariantLpNorm hN μG μN p ψ := by
  rw [ofCovariantSpace_apply, LinearIsometry.norm_map, CovariantPreLp.norm_def]

/-- `ofCovariantPreLp` has dense range in `CovariantLp hN μG μN ξ p`. -/
theorem denseRange_ofCovariantPreLp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    DenseRange (ofCovariantPreLp hN μG μN ξ p) := by
  change DenseRange ⇑(UniformSpace.Completion.toComplₗᵢ :
    CovariantPreLp hN μG μN ξ p →ₗᵢ[ℂ] CovariantLp hN μG μN ξ p)
  rw [UniformSpace.Completion.coe_toComplₗᵢ]; exact UniformSpace.Completion.denseRange_coe

/-- `ofCovariantSpace` has dense range in `CovariantLp hN μG μN ξ p`. -/
theorem denseRange_ofCovariantSpace (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    DenseRange (ofCovariantSpace hN μG μN ξ p) := by
  refine (denseRange_ofCovariantPreLp hN μG μN ξ p).mono ?_
  rintro _ ⟨⟨ψ⟩, rfl⟩; exact ⟨ψ, rfl⟩

/-- Approximation of any `𝔄 : CovariantLp hN μG μN ξ p` within `ε > 0` by an element of
`𝒞_ξ(G, N)`. -/
theorem exists_ofCovariantSpace_norm_sub_lt (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : CovariantSpace G N ξ, ‖ofCovariantSpace hN μG μN ξ p ψ - 𝔄‖ < ε := by
  obtain ⟨ψ, hv⟩ := Metric.denseRange_iff.mp (denseRange_ofCovariantSpace hN μG μN ξ p) 𝔄 ε hε
  rw [dist_comm, dist_eq_norm] at hv; exact ⟨ψ, hv⟩

/-! ### Isometric identification `L^p_1(G, N) ≃ₗᵢ[ℂ] L^p(G ⧸ N)` for the trivial character -/

private lemma norm_trivialCharEquivCc_eq (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (p : ℝ) [hp : Fact (1 ≤ p)]
    (ψ : CovariantSpace G N 1) :
    ‖ccToLp (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) (trivialCharEquivCc hN ψ)‖ =
      ‖ofCovariantSpace hN μG μN 1 p ψ‖ := by
  rw [norm_ccToLp, norm_ofCovariantSpace,
    remark_J1_p_norm_eq hN μG μN (zero_lt_one.trans_le hp.out) ψ]

/-- Isometric Banach isomorphism `L^p_1(G, N) ≃ₗᵢ[ℂ] L^p(G ⧸ N)` extending `trivialCharEquivCc`
when `ξ = 1` is the trivial character of `N` and `1 ≤ p < ∞`. -/
noncomputable def trivialCharLpEquiv (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (p : ℝ) [Fact (1 ≤ p)] :
    CovariantLp hN μG μN 1 p ≃ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed'' hN
  exact (trivialCharEquivCc hN).extendOfIsometry (ofCovariantSpace hN μG μN 1 p)
    (ccToLp (ENNReal.ofReal p) (normalQuotientHaar hN μG μN))
    (denseRange_ofCovariantSpace hN μG μN 1 p)
    (denseRange_ccToLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top (normalQuotientHaar hN μG μN))
    (norm_trivialCharEquivCc_eq hN μG μN p)

/-- Action of `trivialCharLpEquiv` on elements of `𝒞_1(G, N)`. -/
@[simp] theorem trivialCharLpEquiv_ofCovariantSpace (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (p : ℝ) [Fact (1 ≤ p)]
    (ψ : CovariantSpace G N 1) :
    trivialCharLpEquiv hN μG μN p (ofCovariantSpace hN μG μN 1 p ψ) =
      ccToLp (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) (trivialCharEquivCc hN ψ) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed'' hN
  exact (trivialCharEquivCc hN).extendOfIsometry_eq (ofCovariantSpace hN μG μN 1 p)
    (ccToLp (ENNReal.ofReal p) (normalQuotientHaar hN μG μN))
    (denseRange_ofCovariantSpace hN μG μN 1 p)
    (denseRange_ccToLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top (normalQuotientHaar hN μG μN))
    (norm_trivialCharEquivCc_eq hN μG μN p) ψ

/-- Action of `(trivialCharLpEquiv hN μG μN p).symm` on `C_c(G ⧸ N, ℂ)`. -/
@[simp] theorem trivialCharLpEquiv_symm_ccToLp (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (p : ℝ) [Fact (1 ≤ p)]
    (Φ : C_c(G ⧸ N, ℂ)) :
    (trivialCharLpEquiv hN μG μN p).symm
        (ccToLp (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) Φ) =
      ofCovariantSpace hN μG μN 1 p ((trivialCharEquivCc hN).symm Φ) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed'' hN
  exact (trivialCharEquivCc hN).extendOfIsometry_symm_eq (ofCovariantSpace hN μG μN 1 p)
    (ccToLp (ENNReal.ofReal p) (normalQuotientHaar hN μG μN))
    (denseRange_ofCovariantSpace hN μG μN 1 p)
    (denseRange_ccToLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top (normalQuotientHaar hN μG μN))
    (norm_trivialCharEquivCc_eq hN μG μN p) Φ

/-! ### Closed-subspace embedding `L^p_ξ(G, N) →L[ℂ] L^p(G)` for compact normal `N` -/

private lemma norm_ccToLp_covariantSpaceToCc_eq (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [hp : Fact (1 ≤ p)]
    (ψ : CovariantSpace G N ξ) :
    ‖ccToLp (ENNReal.ofReal p) μG (covariantSpaceToCcOfIsCompact hN hNc ξ ψ)‖ =
      (μN.real Set.univ) ^ (1 / p) * ‖ofCovariantSpace hN μG μN ξ p ψ‖ := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hposN : 0 < μN.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (μN Set.univ)) isCompact_univ.measure_lt_top.ne
  rw [norm_ccToLp, norm_ofCovariantSpace, prop_NC_norm_p hN hNc μG μN hp0 ψ, ← mul_assoc,
    ← Real.rpow_add hposN, add_neg_cancel, Real.rpow_zero, one_mul]; rfl

/-- Continuous `ℂ`-linear embedding of `L^p_ξ(G, N)` into `L^p(G)` when `N ◁ G` is compact,
extending the inclusion `𝒞_ξ(G, N) ⊆ C_c(G, ℂ)`. -/
noncomputable def covariantLpToLpOfIsCompact (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    CovariantLp hN μG μN ξ p →L[ℂ] Lp ℂ (ENNReal.ofReal p) μG :=
  extendDenseOfNorm ((ccToLp (ENNReal.ofReal p) μG).comp (covariantSpaceToCcOfIsCompact hN hNc ξ))
    (ofCovariantSpace hN μG μN ξ p) (denseRange_ofCovariantSpace hN μG μN ξ p) fun φ ↦ by
      rw [LinearMap.comp_apply]
      exact (norm_ccToLp_covariantSpaceToCc_eq hN hNc μG μN ξ p φ).le

/-- Agreement of `covariantLpToLpOfIsCompact` with `covariantSpaceToCcOfIsCompact` on `𝒞_ξ(G, N)`.
-/
@[simp] theorem covariantLpToLpOfIsCompact_ofCovariantSpace (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (ψ : CovariantSpace G N ξ) :
    covariantLpToLpOfIsCompact hN hNc μG μN ξ p (ofCovariantSpace hN μG μN ξ p ψ) =
      ccToLp (ENNReal.ofReal p) μG (covariantSpaceToCcOfIsCompact hN hNc ξ ψ) :=
  extendDenseOfNorm_eq _ (ofCovariantSpace hN μG μN ξ p)
    (denseRange_ofCovariantSpace hN μG μN ξ p) _ ψ

/-- Exact norm scaling `‖covariantLpToLpOfIsCompact ... 𝔄‖ = λ_N(N)^{1/p} ‖𝔄‖` for compact normal
`N ◁ G`. -/
theorem norm_covariantLpToLpOfIsCompact (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) :
    ‖covariantLpToLpOfIsCompact hN hNc μG μN ξ p 𝔄‖ = (μN.real Set.univ) ^ (1 / p) * ‖𝔄‖ := by
  refine (denseRange_ofCovariantSpace hN μG μN ξ p).induction ?_
    (isClosed_eq (continuous_norm.comp (covariantLpToLpOfIsCompact hN hNc μG μN ξ p).continuous)
      (continuous_const.mul continuous_norm)) 𝔄
  rintro _ ⟨ψ, rfl⟩; rw [covariantLpToLpOfIsCompact_ofCovariantSpace]
  exact norm_ccToLp_covariantSpaceToCc_eq hN hNc μG μN ξ p ψ

/-- Injectivity of `covariantLpToLpOfIsCompact` for compact normal `N ◁ G`. -/
theorem injective_covariantLpToLpOfIsCompact (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    Function.Injective (covariantLpToLpOfIsCompact hN hNc μG μN ξ p) := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  have hpos : 0 < (μN.real Set.univ) ^ (1 / p) := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (NeZero.ne (μN Set.univ)) isCompact_univ.measure_lt_top.ne) _
  intro x y hxy
  have h0 : ‖covariantLpToLpOfIsCompact hN hNc μG μN ξ p (x - y)‖ = 0 := by
    rw [map_sub, hxy, sub_self, norm_zero]
  rw [norm_covariantLpToLpOfIsCompact, mul_eq_zero] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (h0.resolve_left hpos.ne'))

/-- The image of `CovariantLp hN μG μN ξ p` under `covariantLpToLpOfIsCompact` is a closed subspace
of `Lp ℂ (ENNReal.ofReal p) μG` when `N ◁ G` is compact. -/
theorem isClosed_range_covariantLpToLpOfIsCompact (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    IsClosed (Set.range (covariantLpToLpOfIsCompact hN hNc μG μN ξ p)) := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  let c : ℝ := (μN.real Set.univ) ^ (1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (NeZero.ne (μN Set.univ)) isCompact_univ.measure_lt_top.ne) _
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹)
      (covariantLpToLpOfIsCompact hN hNc μG μN ξ p) :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le), dist_eq_norm, dist_eq_norm, ← map_sub,
        norm_covariantLpToLpOfIsCompact]
      change ‖x - y‖ ≤ c⁻¹ * (c * ‖x - y‖); rw [inv_mul_cancel_left₀ hc_pos.ne']
  exact (hanti.isUniformInducing
    (covariantLpToLpOfIsCompact hN hNc μG μN ξ p).uniformContinuous).isComplete_range.isClosed

/-- Isometric linear embedding `L^p_ξ(G, N) →ₗᵢ[ℂ] L^p(G)` when `N ◁ G` is compact and `μN` is the
probability Haar measure on `N`. -/
noncomputable def covariantLpToLpIsometryOfIsCompact (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] [IsProbabilityMeasure μN] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] :
    CovariantLp hN μG μN ξ p →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) μG where
  toLinearMap := (covariantLpToLpOfIsCompact hN hNc μG μN ξ p).toLinearMap
  norm_map' 𝔄 := by
    change ‖covariantLpToLpOfIsCompact hN hNc μG μN ξ p 𝔄‖ = ‖𝔄‖
    rw [norm_covariantLpToLpOfIsCompact]; simp

/-- Evaluation of `covariantLpToLpIsometryOfIsCompact` via `covariantLpToLpOfIsCompact`. -/
theorem covariantLpToLpIsometryOfIsCompact_apply (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure]
    [μN.IsHaarMeasure] [IsProbabilityMeasure μN] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) :
    covariantLpToLpIsometryOfIsCompact hN hNc μG μN ξ p 𝔄 =
      covariantLpToLpOfIsCompact hN hNc μG μN ξ p 𝔄 := by rfl

end Completion

end

end Papers.arxiv_2103_04929
