module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.ToricRStability

/-!
# VSIT Adjunction and Topological Properties of Toric GIT Strata

This module formalizes under standard Lean axioms Theorem C (`\label{thmC}`), Section 5.5.1
(VSIT Adjunction, Theorem 5.29 `\label{ToricVSIT}` including rationality of worst cocharacters
for rational ample divisors), and Section 5.5.2 (Topological properties of the strata, Theorem
5.31–Corollary 5.33) of Chi-yu Cheng, *Variation of Stratifications From Toric GIT*
(`arXiv:2102.02686v1`), together with a non-vacuity witness on the amply equivalent pair
`(stdProjPlane, chengSingularProjPlaneFan)`. Proposition 5.30 (`\label{union_primitive_collection}`)
is already formalized in `AmplyEquivalentFans.lean` (`biUnion_isPrimitiveCollection_eq_univ` and
`exists_isPrimitiveCollection_mem`) and is reused directly below.

## Main declarations

- **Stratification transport & Cox ray identification**:
  `Stratification.mapHomeomorph`, `rayCoordEquiv`, `rayCoordZariskiHomeomorph`,
  `pointState_rayCoordEquiv`, `rayCoordEquiv_mem_coxIrrelevantLocus_iff`.
- **Rationality of worst cocharacters for `D ∈ ampleConeRat Φ`**:
  `oneParamRatToEuclidean_injective`, `ampleCone_smul_pos`, `rAmpleWorstCochar_smul_pos`,
  `rAmpleWorstCochar_mem_range_oneParamRatToEuclidean`, `rAmpleWorstCocharRat`,
  `rAmpleStratumRat`, `rAmpleFinsetRat`, `rAmpleStrataLtRat`,
  `rAmpleHesselinkStratificationRat`, `rAmpleHesselinkStratificationRat_equivalent`.
- **VSIT adjunction (§5.5.1, Thm. 5.29 `\label{ToricVSIT}` & Thm. C `\label{thmC}`)**:
  `strat_adjunction_real`, `strat_adjunction_rat`, `strat_adjunction_class_rat`,
  `amplyEquivOneParamLinearIsometryEquiv_rAmpleWorstCochar`, `toric_vsit_adjunction_real`,
  `toric_vsit_adjunction_rat`, `theorem_C`, `areRampleSITEquivalent_amplyEquiv_iff`,
  `areRampleSITEquivalent_amplyEquiv_rat_iff`.
- **Topological properties of strata (§5.5.2, Thm. 5.31, Cor. 5.32, Cor. 5.33)**:
  `rAmpleStratumOpens`, `isManifold_rAmpleStratumOpens`, `toric_quotient_strata`,
  `toric_quotient_strata_explicit`, `rAmplePrimCollectionWorstCochar`,
  `closure_strata_primitive_collection`, `toric_strata_intersection`,
  `toric_strata_intersection_of_choice`.
- **Joint non-vacuity witness**:
  `isProjectiveToricFan_stdProjPlane`, `isProjectiveToricFan_chengSingularProjPlaneFan`,
  `witness_vsit_adjunction_stdProjPlane_chengSingular`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 1.1: Theorem C (`\label{thmC}`, lines 177–184).
- Section 5.5.1 (`main.tex` lines 1675–1705): Theorem 5.29 (`\label{ToricVSIT}`),
  printed display (`\label{adjunction_stratification}`), rational slope adjunction
  (`\label{StratAdjunction}`), and rationality of `λ^D_x` for `D ∈ Amp(X_{Σ₂})_ℚ` (line 1701).
- Section 5.5.2 (`main.tex` lines 1706–1767): Proposition 5.30
  (`\label{union_primitive_collection}`, reused via `biUnion_isPrimitiveCollection_eq_univ`),
  Theorem 5.31 (`\label{toric_quotient_strata}`), Corollary 5.32
  (`\label{closure_strata_primitive_collection}`), Corollary 5.33
  (`\label{toric_strata_intersection}`).

## Formalization notes

1. **Theorem 5.29 display (`\label{adjunction_stratification}`, `main.tex` line 1678)**: the printed
   arrow writes `S^{\varphi(\chi_D)}_\lambda \mapsto S^{\chi_D}_{\varphi^*(\lambda)}` with
   `\varphi` and `\varphi^*` swapped relative to Theorem C (`\label{thmC}`, line 181) and the
   proof (`main.tex` lines 1694–1704). Since `\varphi : \Gamma(G_1)_{\mathbb{Q}} \simeq
   \Gamma(G_2)_{\mathbb{Q}}` and `\varphi^* : \mathrm{Cl}(X_{\Sigma_2})_{\mathbb{Q}} \simeq
   \mathrm{Cl}(X_{\Sigma_1})_{\mathbb{Q}}` is its dual, the well-typed assignment for
   `D \in \mathrm{Amp}(X_{\Sigma_2})` and `\lambda \in \Gamma(G_1)` is
   `S^{\varphi^*(\chi_D)}_\lambda \mapsto S^{\chi_D}_{\varphi(\lambda)}`, matching line 181 and
   the proof.
-/

public section

open AlgebraicGeometry ContDiff Set Topology TauCeti TauCeti.Toric
open scoped Manifold Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Stratification Transport and Cox Ray Coordinate Identification -/

section StratificationHomeomorph

namespace Stratification

variable {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂] {𝒜 ℬ : Type*}

/-- Pushforward of a `Stratification Y₁ 𝒜` along a homeomorphism `e : Y₁ ≃ₜ Y₂`. -/
def mapHomeomorph (e : Y₁ ≃ₜ Y₂) (S : Stratification Y₁ 𝒜) : Stratification Y₂ 𝒜 where
  finite_index := S.finite_index
  stratum a := e '' S.stratum a
  order := S.order
  isLocallyClosed_stratum a := by
    obtain ⟨U, Z, hU, hZ, hUZ⟩ := S.isLocallyClosed_stratum a
    refine ⟨e '' U, e '' Z, e.isOpenMap U hU, e.isClosedMap Z hZ, ?_⟩
    rw [← Set.image_inter e.injective, hUZ]
  pairwise_disjoint _ _ hab := Set.disjoint_left.mpr fun _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
    Set.disjoint_left.mp (S.pairwise_disjoint hab) hx₁ (e.injective (h₁.trans h₂.symm) ▸ hx₂)
  iUnion_stratum := by
    rw [← Set.image_iUnion, S.iUnion_stratum, Set.image_univ, e.surjective.range_eq]
  boundary_inter_nonempty_imp_lt a a' hne := by
    obtain ⟨y, ⟨hy_cl, hy_not⟩, hy_a⟩ := hne
    rw [← e.image_closure] at hy_cl
    obtain ⟨x, hx_cl, rfl⟩ := hy_cl
    refine S.boundary_inter_nonempty_imp_lt a a' ⟨x, ⟨hx_cl, fun hx ↦ hy_not ⟨x, hx, rfl⟩⟩, ?_⟩
    let ⟨z, hz, hze⟩ := hy_a
    exact e.injective hze ▸ hz

@[simp, grind =]
theorem mapHomeomorph_stratum (e : Y₁ ≃ₜ Y₂) (S : Stratification Y₁ 𝒜) (a : 𝒜) :
    (S.mapHomeomorph e).stratum a = e '' S.stratum a := by rfl

@[simp, grind =]
theorem mapHomeomorph_lt (e : Y₁ ≃ₜ Y₂) (S : Stratification Y₁ 𝒜) (a a' : 𝒜) :
    (S.mapHomeomorph e).lt a a' ↔ S.lt a a' := by rfl

/-- Transport equivalence of `mapHomeomorph`: `(S₁.mapHomeomorph e).Equivalent S₂` holds iff
`S₁` and `S₂` are equivalent up to `e`. -/
theorem mapHomeomorph_equivalent_iff (e : Y₁ ≃ₜ Y₂) (S₁ : Stratification Y₁ 𝒜)
    (S₂ : Stratification Y₂ ℬ) :
    (S₁.mapHomeomorph e).Equivalent S₂ ↔
      ∃ Φ : 𝒜 ≃ ℬ, (∀ a : 𝒜, S₂.stratum (Φ a) = e '' S₁.stratum a) ∧
        ∀ a a' : 𝒜, S₂.lt (Φ a') (Φ a) ↔ S₁.lt a' a := by
  simp [Stratification.equivalent_iff, Stratification.preservesStrata_iff]

/-- Congruence of `Stratification.Equivalent` under `mapHomeomorph e`. -/
theorem equivalent_mapHomeomorph_iff (e : Y₁ ≃ₜ Y₂) (S₁ : Stratification Y₁ 𝒜)
    (S₂ : Stratification Y₁ ℬ) :
    (S₁.mapHomeomorph e).Equivalent (S₂.mapHomeomorph e) ↔ S₁.Equivalent S₂ := by
  simp only [Stratification.equivalent_iff, Stratification.preservesStrata_iff,
    mapHomeomorph_stratum, mapHomeomorph_lt, Set.image_eq_image e.injective]

end Stratification

end StratificationHomeomorph

section RayCoordIdentification

/-- Coordinate reindexing equivalence `(ι₁ → ℂ) ≃ (ι₂ → ℂ)` induced by `e : ι₁ ≃ ι₂`,
sending `x ↦ (fun ν ↦ x (e.symm ν))`. -/
def rayCoordEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) : (ι₁ → ℂ) ≃ (ι₂ → ℂ) where
  toFun x ν := x (e.symm ν)
  invFun y ρ := y (e ρ)
  left_inv x := funext fun ρ ↦ by simp
  right_inv y := funext fun ν ↦ by simp

@[simp, grind =]
theorem rayCoordEquiv_apply {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ι₁ → ℂ) (ν : ι₂) :
    rayCoordEquiv e x ν = x (e.symm ν) := by rfl

theorem rayCoordEquiv_apply_map {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ι₁ → ℂ) (ρ : ι₁) :
    rayCoordEquiv e x (e ρ) = x ρ := by simp

@[simp]
theorem rayCoordEquiv_symm {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (rayCoordEquiv e).symm = rayCoordEquiv e.symm := by ext y ρ; rfl

private lemma preimage_rayCoordEquiv_zeroLocus {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₂ ℂ)) :
    (rayCoordEquiv e) ⁻¹' MvPolynomial.zeroLocus ℂ I =
      MvPolynomial.zeroLocus ℂ (I.map (MvPolynomial.rename e.symm).toRingHom) := by
  ext x; simp only [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff]
  have haeval (p : MvPolynomial ι₂ ℂ) :
      MvPolynomial.aeval (rayCoordEquiv e x) p =
        MvPolynomial.aeval x (MvPolynomial.rename e.symm p) := by
    rw [MvPolynomial.aeval_rename]; rfl
  refine ⟨fun hx q hq ↦ ?_, fun hx p hp ↦ ?_⟩
  · rw [Ideal.map] at hq
    refine Submodule.span_induction (p := fun r _ ↦ MvPolynomial.aeval x r = 0) ?_
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hq
    rintro _ ⟨p, hp, rfl⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← haeval p]; exact hx p hp
  · rw [haeval p]; exact hx (MvPolynomial.rename e.symm p) (Ideal.mem_map_of_mem _ hp)

private lemma continuous_rayCoordEquiv_affineZariski {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    @Continuous (ι₁ → ℂ) (ι₂ → ℂ)
      (affineZariskiTopology ℂ ι₁) (affineZariskiTopology ℂ ι₂) (rayCoordEquiv e) := by
  rw [@continuous_iff_isClosed (ι₁ → ℂ) (ι₂ → ℂ)
    (affineZariskiTopology ℂ ι₁) (affineZariskiTopology ℂ ι₂)]
  intro S hS; obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp hS
  rw [preimage_rayCoordEquiv_zeroLocus e I]; exact isClosed_affineZariski_zeroLocus _

/-- Affine Zariski homeomorphism `(ι₁ → ℂ) ≃ₜ (ι₂ → ℂ)` induced by a ray bijection
`e : ι₁ ≃ ι₂`. -/
def rayCoordZariskiHomeomorph {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    @Homeomorph (ι₁ → ℂ) (ι₂ → ℂ) (affineZariskiTopology ℂ ι₁) (affineZariskiTopology ℂ ι₂) :=
  @Homeomorph.mk (ι₁ → ℂ) (ι₂ → ℂ) (affineZariskiTopology ℂ ι₁) (affineZariskiTopology ℂ ι₂)
    (rayCoordEquiv e) (continuous_rayCoordEquiv_affineZariski e)
    (by change @Continuous (ι₂ → ℂ) (ι₁ → ℂ) (affineZariskiTopology ℂ ι₂)
          (affineZariskiTopology ℂ ι₁) (rayCoordEquiv e.symm)
        exact continuous_rayCoordEquiv_affineZariski e.symm)

@[simp]
theorem coe_rayCoordZariskiHomeomorph {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (rayCoordZariskiHomeomorph e : (ι₁ → ℂ) → (ι₂ → ℂ)) = rayCoordEquiv e := by rfl

@[simp]
theorem pointState_rayCoordEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (x : ι₁ → ℂ) :
    pointState (rayCoordEquiv e x) = (pointState x).map e.toEmbedding := by
  ext ν
  simp only [mem_pointState_iff, Finset.mem_map, Equiv.toEmbedding_apply, rayCoordEquiv_apply]
  exact ⟨fun hx ↦ ⟨e.symm ν, hx, e.apply_symm_apply ν⟩,
    fun ⟨ρ, hρ, h⟩ ↦ by simpa [← h] using hρ⟩

section CoxRayIdentification

variable {N₁ V₁ N₂ V₂ : Type*}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂}
  {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}

@[simp, grind =]
theorem rayCoordEquiv_mem_coxIrrelevantLocus_iff {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : Φ₁.Ray → ℂ) :
    rayCoordEquiv Ψ x ∈ coxIrrelevantLocus Φ₂ ↔ x ∈ coxIrrelevantLocus Φ₁ := by
  rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection,
    coxIrrelevantLocus_eq_iUnion_primitiveCollection]
  simp only [Set.mem_iUnion, mem_primitiveCollectionLocus_iff, exists_prop]
  constructor
  · rintro ⟨C₂, hC₂, hx₂⟩
    let C₁ : Finset Φ₁.Ray := C₂.map Ψ.symm.toEmbedding
    have hC₁_map : C₁.map Ψ.toEmbedding = C₂ := by ext ν; simp [C₁]
    refine ⟨C₁, (hΨ.isPrimitiveCollection_map_iff C₁).mp (hC₁_map ▸ hC₂), fun ρ hρ ↦ ?_⟩
    simpa using hx₂ (Ψ ρ) (by simpa [C₁] using hρ)
  · rintro ⟨C₁, hC₁, hx₁⟩
    refine ⟨C₁.map Ψ.toEmbedding, (hΨ.isPrimitiveCollection_map_iff C₁).mpr hC₁, fun ν hν ↦ ?_⟩
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hν
    simpa using hx₁ ρ hρ

theorem image_rayCoordEquiv_coxIrrelevantLocus {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    rayCoordEquiv Ψ '' coxIrrelevantLocus Φ₁ = coxIrrelevantLocus Φ₂ := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx,
    fun hy ↦ ⟨(rayCoordEquiv Ψ).symm y, (rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ _).mp
      (by rwa [(rayCoordEquiv Ψ).apply_symm_apply y]), (rayCoordEquiv Ψ).apply_symm_apply y⟩⟩

theorem preimage_rayCoordEquiv_coxIrrelevantLocus {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (rayCoordEquiv Ψ) ⁻¹' coxIrrelevantLocus Φ₂ = coxIrrelevantLocus Φ₁ := by
  ext x; exact rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x

theorem image_rayCoordEquiv_compl_coxIrrelevantLocus {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    rayCoordEquiv Ψ '' (coxIrrelevantLocus Φ₁)ᶜ = (coxIrrelevantLocus Φ₂)ᶜ := by
  rw [Set.image_compl_eq (rayCoordEquiv Ψ).bijective, image_rayCoordEquiv_coxIrrelevantLocus hΨ]

end CoxRayIdentification

end RayCoordIdentification

/-! ### 2. Rationality of Worst Cocharacters for `D ∈ ampleConeRat Φ` -/

section RationalWorstCocharacters

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Injectivity of `oneParamRatToEuclidean Φ : ℚ ⊗[ℤ] Γ(G) →ₗ[ℚ] OneParamEuclidean Φ`. -/
theorem oneParamRatToEuclidean_injective (Φ : Fan i) :
    Function.Injective (oneParamRatToEuclidean Φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply oneParamToRayRat_injective Φ
  ext ρ
  have h0 : ((oneParamToRayRat Φ x ρ : ℚ) : ℝ) = 0 := by
    rw [← oneParamRatToEuclidean_ofLp Φ x ρ, hx]; rfl
  simpa using Rat.cast_eq_zero.mp h0

private theorem exists_pos_nat_smul_eq_tmul_rat {A : Type*} [AddCommGroup A] (x : ℚ ⊗[ℤ] A) :
    ∃ (k : ℕ) (a : A), 0 < k ∧ (k : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] a := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.num • a, q.den_pos, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm (q.den : ℚ), q.mul_den_eq_num,
      TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  | add _ _ h₁ h₂ =>
    obtain ⟨k₁, a₁, hk₁, hx₁⟩ := h₁; obtain ⟨k₂, a₂, hk₂, hx₂⟩ := h₂
    refine ⟨k₁ * k₂, (k₂ : ℤ) • a₁ + (k₁ : ℤ) • a₂, Nat.mul_pos hk₁ hk₂, ?_⟩
    rw [Nat.cast_mul, smul_add, mul_comm (k₁ : ℚ), mul_smul, hx₁, mul_comm (k₂ : ℚ), mul_smul,
      hx₂, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Int.cast_natCast]

/-- Positive scalar closure of `ampleCone Φ`: `c • D ∈ ampleCone Φ` for `0 < c` and
`D ∈ ampleCone Φ`. -/
theorem ampleCone_smul_pos {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {c : ℝ} (hc : 0 < c)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) : c • D ∈ ampleCone Φ := by
  rw [ampleCone_eq_convexConeHull_ample hproj] at hD ⊢
  exact (ConvexCone.hull ℝ _).smul_mem hc hD

private theorem coneMinimizer_smul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {c : ℝ} (hc : 0 < c) (f : Module.Dual ℝ W)
    {σ : PointedCone ℝ W} (hσ : σ.FG) (hf : ∃ v ∈ σ, f v < 0)
    (hcf : ∃ v ∈ σ, (c • f) v < 0) :
    coneMinimizer (c • f) σ hσ hcf = c • coneMinimizer f σ hσ hf := by
  have hcand : ∀ w : W, w ∈ coneMinCandidates (c • f) σ hσ ↔
      ∃ v ∈ coneMinCandidates f σ hσ, c • v = w := by
    intro w
    simp only [mem_coneMinCandidates_iff, rieszDual_smul, map_smul]
    refine ⟨fun ⟨F, hF, hw, hwσ⟩ ↦ ?_, fun ⟨v, ⟨F, hF, hv, hvσ⟩, hcv⟩ ↦
      ⟨F, hF, by rw [← smul_neg, hv, hcv], hcv ▸ σ.smul_mem hc.le hvσ⟩⟩
    refine ⟨-orthProj (Submodule.span ℝ (F : Set W)) (rieszDual f), ⟨F, hF, rfl, ?_⟩, ?_⟩
    · have hcinv : c⁻¹ • w ∈ σ := σ.smul_mem (inv_pos.mpr hc).le hwσ
      rwa [← hw, ← smul_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hcinv
    · rw [smul_neg, hw]
  let v₀ := coneMinimizer f σ hσ hf
  have hv₀_cand : c • v₀ ∈ coneMinCandidates (c • f) σ hσ :=
    (hcand (c • v₀)).mpr ⟨v₀, coneMinimizer_mem_candidates f σ hσ hf, rfl⟩
  refine (eq_coneMinimizer_of_forall_norm_le hσ hcf hv₀_cand fun w' hw' ↦ ?_).symm
  obtain ⟨v', hv', rfl⟩ := (hcand w').mp hw'
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left ((coneMinimizer_spec f σ hσ hf).2.2.2.1 v' hv') hc.le

/-- Positive scalar homogeneity of `rAmpleWorstCochar`: for `0 < c`,
`λ^{c • D}_x = c • λ^D_x`. -/
theorem rAmpleWorstCochar_smul_pos {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {c : ℝ}
    (hc : 0 < c) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleWorstCochar Φ hproj (c • D) (ampleCone_smul_pos hproj hc hD) hx =
      c • rAmpleWorstCochar Φ hproj D hD hx := by
  let hΓ := isIntegralLattice_oneParamToEuclidean Φ
  let v := rAmpleWorstCochar Φ hproj D hD hx
  have hxv : x ∈ rAmpleStratum Φ hproj D hD v := mem_rAmpleStratum_iff.mpr ⟨hx, rfl⟩
  rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v, mem_realFunctionalStratum_iff] at hxv
  obtain ⟨⟨u, hu, hfu⟩, hcm⟩ := hxv
  have hcf : ∃ w ∈ pointCone hΓ Φ.coxRayWeight x, picardRealFunctional Φ (c • D) w < 0 :=
    ⟨u, hu, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hfu⟩
  have hcm_smul : coneMinimizer (picardRealFunctional Φ (c • D)) (pointCone hΓ Φ.coxRayWeight x)
      (isRationalPolyhedralCone_pointCone hΓ Φ.coxRayWeight x).fg hcf = c • v := by
    rw [← hcm]
    have hsm : picardRealFunctional Φ (c • D) = c • picardRealFunctional Φ D := map_smul _ c D
    simpa only [hsm] using coneMinimizer_smul hc (picardRealFunctional Φ D)
      (isRationalPolyhedralCone_pointCone hΓ Φ.coxRayWeight x).fg ⟨u, hu, hfu⟩ (by rwa [← hsm])
  exact (mem_rAmpleStratum_iff.mp <| (rAmpleStratum_eq_realFunctionalStratum Φ hproj
    (ampleCone_smul_pos hproj hc hD) (c • v)).symm ▸ mem_realFunctionalStratum_iff.mpr
      ⟨hcf, hcm_smul⟩).2

/-- **Rationality of worst cocharacters (`main.tex` line 1701)**: when `D ∈ ampleConeRat Φ` is a
rational ample divisor and `x ∈ coxIrrelevantLocus Φ`, the worst vector `λ^D_x` belongs to the
rational subspace `LinearMap.range (oneParamRatToEuclidean Φ)`. -/
theorem rAmpleWorstCochar_mem_range_oneParamRatToEuclidean {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardRat Φ} (hD : D ∈ ampleConeRat Φ)
    {x : Φ.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ) :
    rAmpleWorstCochar Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD) hx ∈
      LinearMap.range (oneParamRatToEuclidean Φ) := by
  obtain ⟨k, p, hk, hkD⟩ := exists_pos_nat_smul_eq_tmul_rat D
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hreal : (k : ℝ) • picardRatToReal Φ D = picardToReal Φ p := by
    have h := congrArg (picardRatToReal Φ) hkD
    rwa [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, picardRatToReal_tmul,
      Rat.cast_one, one_smul] at h
  have hp_cone : picardToReal Φ p ∈ ampleCone Φ :=
    hreal ▸ ampleCone_smul_pos hproj hk_pos (mem_ampleConeRat_iff.mp hD)
  have hp : IsAmplePicardClass Φ p := (isAmplePicardClass_iff_mem_ampleCone hproj p).mpr hp_cone
  let hΓ := isIntegralLattice_oneParamToEuclidean Φ
  let h_inner := oneParamToEuclidean_inner_int Φ; let χ := Φ.picardToClassGroupHom p
  have hx_us : x ∈ diagUnstableLocus Φ.coxRayWeight χ := (bad_locus_ample hproj hp).symm ▸ hx
  let lam := diagWorstCochar hΓ h_inner Φ.coxRayWeight χ hx_us
  have hlam_mem : lam ∈ diagStrataFinset hΓ h_inner Φ.coxRayWeight χ :=
    (mem_diagStrataFinset_iff hΓ h_inner).mpr ⟨x, hx_us, rfl⟩
  have hx_diag : x ∈ diagStratum hΓ h_inner Φ.coxRayWeight χ lam :=
    (mem_diagStratum_iff hΓ h_inner).mpr ⟨hx_us, rfl⟩
  rw [diagStratum_eq_realFunctionalStratum hΓ h_inner hlam_mem,
    ← picardRealFunctional_picardToReal Φ p,
    ← rAmpleStratum_eq_realFunctionalStratum Φ hproj hp_cone, mem_rAmpleStratum_iff] at hx_diag
  have hv_scale : (k : ℝ) • rAmpleWorstCochar Φ hproj (picardRatToReal Φ D)
      (mem_ampleConeRat_iff.mp hD) hx = cocharMinimizerVec hΓ χ lam := by
    rw [← hx_diag.2, ← rAmpleWorstCochar_smul_pos hproj hk_pos (mem_ampleConeRat_iff.mp hD) hx]
    congr 1
  obtain ⟨m, hm⟩ := h_inner lam lam
  have hm_sq : ‖oneParamToEuclidean Φ lam‖ ^ 2 = (m : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hm]
  let q₀ : ℚ := (-diagPairing χ lam : ℚ) / (m : ℚ)
  have hq₀ : ((q₀ : ℚ) : ℝ) =
      -diagCharDual hΓ χ (oneParamToEuclidean Φ lam) / ‖oneParamToEuclidean Φ lam‖ ^ 2 := by
    rw [diagCharDual_apply, hm_sq]; simp [q₀]
  have hcm_rat : cocharMinimizerVec hΓ χ lam = oneParamRatToEuclidean Φ (q₀ ⊗ₜ[ℤ] lam) := by
    rw [cocharMinimizerVec_def, ← hq₀, oneParamRatToEuclidean_tmul]
  refine ⟨(k : ℚ)⁻¹ • (q₀ ⊗ₜ[ℤ] lam), ?_⟩
  rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast, ← hcm_rat,
    ← hv_scale, inv_smul_smul₀ hk_pos.ne']

/-- The canonical rational `χ_D`-worst vector `λ^D_x ∈ ℚ ⊗[ℤ] Γ(G)` for `D ∈ ampleConeRat Φ`
and `x ∈ coxIrrelevantLocus Φ`. -/
noncomputable def rAmpleWorstCocharRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) : ℚ ⊗[ℤ] OneParamSubgroup Φ :=
  (rAmpleWorstCochar_mem_range_oneParamRatToEuclidean hproj hD hx).choose

@[simp, grind =]
theorem oneParamRatToEuclidean_rAmpleWorstCocharRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardRat Φ} (hD : D ∈ ampleConeRat Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) :
    oneParamRatToEuclidean Φ (rAmpleWorstCocharRat Φ hproj D hD hx) =
      rAmpleWorstCochar Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD) hx :=
  (rAmpleWorstCochar_mem_range_oneParamRatToEuclidean hproj hD hx).choose_spec

theorem eq_rAmpleWorstCocharRat_iff (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardRat Φ} (hD : D ∈ ampleConeRat Φ) {x : Φ.Ray → ℂ}
    (hx : x ∈ coxIrrelevantLocus Φ) {u : ℚ ⊗[ℤ] OneParamSubgroup Φ} :
    rAmpleWorstCocharRat Φ hproj D hD hx = u ↔
      rAmpleWorstCochar Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD) hx =
        oneParamRatToEuclidean Φ u := by
  rw [← oneParamRatToEuclidean_rAmpleWorstCocharRat Φ hproj hD hx]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ oneParamRatToEuclidean_injective Φ h⟩

/-- The rational Hesselink stratum `S^{χ_D}_u` (`u : ℚ ⊗[ℤ] Γ(G)`) for `D ∈ ampleConeRat Φ`. -/
def rAmpleStratumRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardRat Φ)
    (hD : D ∈ ampleConeRat Φ) (u : ℚ ⊗[ℤ] OneParamSubgroup Φ) : Set (Φ.Ray → ℂ) :=
  {x : Φ.Ray → ℂ | ∃ hx : x ∈ coxIrrelevantLocus Φ, rAmpleWorstCocharRat Φ hproj D hD hx = u}

@[simp, grind =]
theorem mem_rAmpleStratumRat_iff {Φ : Fan i} {hproj : IsProjectiveToricFan Φ} {D : PicardRat Φ}
    {hD : D ∈ ampleConeRat Φ} {u : ℚ ⊗[ℤ] OneParamSubgroup Φ} {x : Φ.Ray → ℂ} :
    x ∈ rAmpleStratumRat Φ hproj D hD u ↔
      ∃ hx : x ∈ coxIrrelevantLocus Φ, rAmpleWorstCocharRat Φ hproj D hD hx = u := Iff.rfl

theorem rAmpleStratumRat_eq_rAmpleStratum (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardRat Φ} (hD : D ∈ ampleConeRat Φ) (u : ℚ ⊗[ℤ] OneParamSubgroup Φ) :
    rAmpleStratumRat Φ hproj D hD u =
      rAmpleStratum Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD)
        (oneParamRatToEuclidean Φ u) := by
  ext x; simp only [mem_rAmpleStratumRat_iff, mem_rAmpleStratum_iff,
    eq_rAmpleWorstCocharRat_iff Φ hproj hD]

/-- The finite rational index set `Λ^D ⊆ ℚ ⊗[ℤ] Γ(G)` for `D ∈ ampleConeRat Φ`. -/
noncomputable def rAmpleFinsetRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) : Finset (ℚ ⊗[ℤ] OneParamSubgroup Φ) :=
  (rAmpleFinset Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD)).preimage
    (oneParamRatToEuclidean Φ) (oneParamRatToEuclidean_injective Φ).injOn

@[simp, grind =]
theorem mem_rAmpleFinsetRat_iff {Φ : Fan i} {hproj : IsProjectiveToricFan Φ} {D : PicardRat Φ}
    {hD : D ∈ ampleConeRat Φ} {u : ℚ ⊗[ℤ] OneParamSubgroup Φ} :
    u ∈ rAmpleFinsetRat Φ hproj D hD ↔
      oneParamRatToEuclidean Φ u ∈
        rAmpleFinset Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD) :=
  Finset.mem_preimage

theorem mem_rAmpleFinsetRat_iff_exists_point {Φ : Fan i} {hproj : IsProjectiveToricFan Φ}
    {D : PicardRat Φ} {hD : D ∈ ampleConeRat Φ} {u : ℚ ⊗[ℤ] OneParamSubgroup Φ} :
    u ∈ rAmpleFinsetRat Φ hproj D hD ↔
      ∃ (x : Φ.Ray → ℂ) (hx : x ∈ coxIrrelevantLocus Φ),
        rAmpleWorstCocharRat Φ hproj D hD hx = u := by
  rw [mem_rAmpleFinsetRat_iff, mem_rAmpleFinset_iff_exists_point]
  exact exists_congr fun x ↦ exists_congr fun hx ↦
    (eq_rAmpleWorstCocharRat_iff Φ hproj hD hx).symm

/-- Canonical bijection between the rational stratum index finset `rAmpleFinsetRat` and
`rAmpleFinset`. -/
noncomputable def rAmpleFinsetRatEquiv (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardRat Φ} (hD : D ∈ ampleConeRat Φ) :
    rAmpleFinsetRat Φ hproj D hD ≃
      rAmpleFinset Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD) where
  toFun u := ⟨oneParamRatToEuclidean Φ u.1, mem_rAmpleFinsetRat_iff.mp u.2⟩
  invFun v :=
    let hx := (mem_rAmpleFinset_iff_exists_point.mp v.2).choose_spec
    ⟨rAmpleWorstCocharRat Φ hproj D hD hx.choose, mem_rAmpleFinsetRat_iff.mpr (by
      rw [oneParamRatToEuclidean_rAmpleWorstCocharRat, hx.choose_spec]; exact v.2)⟩
  left_inv u := Subtype.ext <| oneParamRatToEuclidean_injective Φ <| by
    have hv := (mem_rAmpleFinset_iff_exists_point.mp (mem_rAmpleFinsetRat_iff.mp u.2)).choose_spec
    dsimp only; rw [oneParamRatToEuclidean_rAmpleWorstCocharRat, hv.choose_spec]
  right_inv v := Subtype.ext <| by
    have hv := (mem_rAmpleFinset_iff_exists_point.mp v.2).choose_spec
    dsimp only; rw [oneParamRatToEuclidean_rAmpleWorstCocharRat, hv.choose_spec]

/-- Strict partial order on `Option (rAmpleFinsetRat Φ hproj D hD)`. -/
def rAmpleStrataLtRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardRat Φ)
    (hD : D ∈ ampleConeRat Φ) :
    Option (rAmpleFinsetRat Φ hproj D hD) → Option (rAmpleFinsetRat Φ hproj D hD) → Prop
  | none, some _ => True
  | some u', some u => ‖oneParamRatToEuclidean Φ u'.1‖ < ‖oneParamRatToEuclidean Φ u.1‖
  | _, none => False

@[simp]
theorem rAmpleStrataLtRat_none_some (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) (u : rAmpleFinsetRat Φ hproj D hD) :
    rAmpleStrataLtRat Φ hproj D hD none (some u) ↔ True := Iff.rfl

@[simp]
theorem rAmpleStrataLtRat_some_some (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) (u' u : rAmpleFinsetRat Φ hproj D hD) :
    rAmpleStrataLtRat Φ hproj D hD (some u') (some u) ↔
      ‖oneParamRatToEuclidean Φ u'.1‖ < ‖oneParamRatToEuclidean Φ u.1‖ := Iff.rfl

@[simp]
theorem rAmpleStrataLtRat_none (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardRat Φ)
    (hD : D ∈ ampleConeRat Φ) (a : Option (rAmpleFinsetRat Φ hproj D hD)) :
    rAmpleStrataLtRat Φ hproj D hD a none ↔ False := by cases a <;> rfl

theorem isStrictOrder_rAmpleStrataLtRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) :
    IsStrictOrder (Option (rAmpleFinsetRat Φ hproj D hD)) (rAmpleStrataLtRat Φ hproj D hD) where
  irrefl a := by cases a <;> simp
  trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [rAmpleStrataLtRat_none_some,
      rAmpleStrataLtRat_some_some, rAmpleStrataLtRat_none] at hab hbc ⊢
    · exact hab.trans hbc

/-- The rational Hesselink stratification of `ℂ^{Φ(1)}` induced by `D ∈ ampleConeRat Φ`,
indexed over `Option (rAmpleFinsetRat Φ hproj D hD)`. -/
noncomputable def rAmpleHesselinkStratificationRat (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) :
    ZariskiStratification Φ.Ray (Option (rAmpleFinsetRat Φ hproj D hD)) :=
  let S := rAmpleHesselinkStratification Φ hproj (picardRatToReal Φ D) (mem_ampleConeRat_iff.mp hD)
  let e := (rAmpleFinsetRatEquiv Φ hproj hD).optionCongr
  @Stratification.mk (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
    (Option (rAmpleFinsetRat Φ hproj D hD)) inferInstance
    (fun a ↦ a.elim ((coxIrrelevantLocus Φ)ᶜ) fun u ↦ rAmpleStratumRat Φ hproj D hD u.1)
    (partialOrderOfStrictOrder (rAmpleStrataLtRat Φ hproj D hD)
      (isStrictOrder_rAmpleStrataLtRat Φ hproj D hD))
    (fun a ↦ by
      let _ : TopologicalSpace (Φ.Ray → ℂ) := affineZariskiTopology ℂ Φ.Ray
      rcases a with _ | u
      · simpa [S] using S.isLocallyClosed_stratum none
      · have h := S.isLocallyClosed_stratum (some ((rAmpleFinsetRatEquiv Φ hproj hD) u))
        simpa [S, rAmpleFinsetRatEquiv, rAmpleStratumRat_eq_rAmpleStratum] using h)
    (fun a b hab ↦ by
      let _ : TopologicalSpace (Φ.Ray → ℂ) := affineZariskiTopology ℂ Φ.Ray
      have hdisj : Disjoint (S.stratum (e a)) (S.stratum (e b)) :=
        S.pairwise_disjoint fun h ↦ hab (e.injective h)
      dsimp only [Function.onFun]
      rcases a with _ | u₁ <;> rcases b with _ | u₂
      · exact absurd rfl hab
      · simpa [e, S, rAmpleFinsetRatEquiv, rAmpleStratumRat_eq_rAmpleStratum] using hdisj
      · simpa [e, S, rAmpleFinsetRatEquiv, rAmpleStratumRat_eq_rAmpleStratum] using hdisj
      · simpa [e, S, rAmpleFinsetRatEquiv, rAmpleStratumRat_eq_rAmpleStratum] using hdisj)
    (by
      let _ : TopologicalSpace (Φ.Ray → ℂ) := affineZariskiTopology ℂ Φ.Ray
      rw [← S.iUnion_stratum]
      ext x
      simp only [Set.mem_iUnion, Option.exists, Option.elim_none, Option.elim_some, S,
        rAmpleHesselinkStratification_stratum_none, rAmpleHesselinkStratification_stratum_some]
      refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨(rAmpleFinsetRatEquiv Φ hproj hD) u, ?_⟩,
        fun ⟨v, hv⟩ ↦ ⟨(rAmpleFinsetRatEquiv Φ hproj hD).symm v, ?_⟩⟩
      · have hval : ((rAmpleFinsetRatEquiv Φ hproj hD) u).1 = oneParamRatToEuclidean Φ u.1 := rfl
        rw [hval, ← rAmpleStratumRat_eq_rAmpleStratum]; exact hu
      · have hval : oneParamRatToEuclidean Φ ((rAmpleFinsetRatEquiv Φ hproj hD).symm v).1 = v.1 :=
          congrArg Subtype.val ((rAmpleFinsetRatEquiv Φ hproj hD).apply_symm_apply v)
        rwa [rAmpleStratumRat_eq_rAmpleStratum, hval])
    (fun a a' hne ↦ by
      let _ : TopologicalSpace (Φ.Ray → ℂ) := affineZariskiTopology ℂ Φ.Ray
      have hlt : S.lt (e a') (e a) := S.boundary_inter_nonempty_imp_lt (e a) (e a') (by
        rcases a with _ | u <;> rcases a' with _ | u' <;>
          simpa [e, S, rAmpleFinsetRatEquiv, rAmpleStratumRat_eq_rAmpleStratum] using hne)
      change rAmpleStrataLtRat Φ hproj D hD a' a
      rcases a with _ | u <;> rcases a' with _ | u'
      · simp [e, S] at hlt
      · simp [e, S] at hlt
      · trivial
      · simpa [e, S, rAmpleFinsetRatEquiv] using hlt)

@[simp]
theorem rAmpleHesselinkStratificationRat_stratum_none (Φ : Fan i)
    (hproj : IsProjectiveToricFan Φ) (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ) :
    @Stratification.stratum (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) _
      (rAmpleHesselinkStratificationRat Φ hproj D hD) none = (coxIrrelevantLocus Φ)ᶜ := by rfl

@[simp]
theorem rAmpleHesselinkStratificationRat_stratum_some (Φ : Fan i)
    (hproj : IsProjectiveToricFan Φ) (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ)
    (u : rAmpleFinsetRat Φ hproj D hD) :
    @Stratification.stratum (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) _
      (rAmpleHesselinkStratificationRat Φ hproj D hD) (some u) =
      rAmpleStratumRat Φ hproj D hD u.1 := by rfl

@[simp]
theorem rAmpleHesselinkStratificationRat_lt_apply (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardRat Φ) (hD : D ∈ ampleConeRat Φ)
    (a b : Option (rAmpleFinsetRat Φ hproj D hD)) :
    @Stratification.lt (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) _
      (rAmpleHesselinkStratificationRat Φ hproj D hD) a b ↔
      rAmpleStrataLtRat Φ hproj D hD a b := by rfl

/-- Equivalence between `rAmpleHesselinkStratificationRat` and `rAmpleHesselinkStratification`
for `D ∈ ampleConeRat Φ`. -/
theorem rAmpleHesselinkStratificationRat_equivalent (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    {D : PicardRat Φ} (hD : D ∈ ampleConeRat Φ) :
    @Stratification.Equivalent (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratificationRat Φ hproj D hD)
      (rAmpleHesselinkStratification Φ hproj (picardRatToReal Φ D)
        (mem_ampleConeRat_iff.mp hD)) := by
  refine ⟨(rAmpleFinsetRatEquiv Φ hproj hD).optionCongr, fun o ↦ ?_, fun a a' ↦ ?_⟩
  · rcases o with _ | u <;> simp [rAmpleFinsetRatEquiv, rAmpleStratumRat_eq_rAmpleStratum]
  · rcases a with _ | u <;> rcases a' with _ | u' <;> simp [rAmpleFinsetRatEquiv]

theorem scalarDiagPairing_picardToClassRat_eq_picardRealFunctional (Φ : Fan i)
    (D : PicardRat Φ) (x : ℚ ⊗[ℤ] OneParamSubgroup Φ) :
    (scalarDiagPairing ℚ Φ.ToricClassGroup (picardToClassRat Φ D) x : ℝ) =
      picardRealFunctional Φ (picardRatToReal Φ D) (oneParamRatToEuclidean Φ x) := by
  induction D using TensorProduct.inductionOn with
  | add D₁ D₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Rat.cast_add, h₁, h₂]
  | tmul q₁ p =>
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, Rat.cast_add, h₁, h₂]
    | tmul q₂ lam =>
      simp only [picardToClassRat_tmul, scalarDiagPairing_tmul, diagPairing_apply, Rat.cast_mul,
        Rat.cast_intCast, picardRatToReal_tmul, oneParamRatToEuclidean_tmul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, picardRealFunctional_picardToReal, diagCharDual_apply]
      ring

end RationalWorstCocharacters

/-! ### 3. VSIT Adjunction (§5.5.1, Theorem 5.29 & Theorem C) -/

section VSITAdjunction

variable {N₁ V₁ N₂ V₂ : Type*}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂}
  {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}

theorem norm_amplyEquivOneParamLinearIsometryEquiv {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (v : OneParamEuclidean Φ₁) :
    ‖amplyEquivOneParamLinearIsometryEquiv hΨ v‖ = ‖v‖ :=
  (amplyEquivOneParamLinearIsometryEquiv hΨ).norm_map v

theorem norm_oneParamRatToEuclidean_amplyEquivOneParamRatIso {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    ‖oneParamRatToEuclidean Φ₂ (amplyEquivOneParamRatIso hΨ x)‖ =
      ‖oneParamRatToEuclidean Φ₁ x‖ := by
  rw [← amplyEquivOneParamLinearIsometryEquiv_oneParamRatToEuclidean]
  exact norm_amplyEquivOneParamLinearIsometryEquiv hΨ _

/-- **Real slope adjunction (`\label{StratAdjunction}`, real extension)**: for amply equivalent
complete fans `Φ₁, Φ₂`, `rAmpleSlope Φ₁ (φ^* D) v = rAmpleSlope Φ₂ D (φ v)`. -/
theorem strat_adjunction_real (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (D : PicardReal Φ₂) (v : OneParamEuclidean Φ₁) :
    rAmpleSlope Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D) v =
      rAmpleSlope Φ₂ D (amplyEquivOneParamLinearIsometryEquiv hΨ v) := by
  rw [rAmpleSlope_def, rAmpleSlope_def, picardRealFunctional_amplyEquivPicardRealIso,
    norm_amplyEquivOneParamLinearIsometryEquiv]

/-- **Class-group rational slope adjunction (`\label{StratAdjunction}`, `main.tex` line 1694)**:
for all `c ∈ Cl(X_{Φ₂})_ℚ` and `λ ∈ Γ(G₁)_ℚ`,
`⟨φ^*(c), λ⟩ / ‖λ‖₁ = ⟨c, φ(λ)⟩ / ‖φ(λ)‖₂`. -/
theorem strat_adjunction_class_rat {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (c : ℚ ⊗[ℤ] Φ₂.ToricClassGroup) (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    (scalarDiagPairing ℚ Φ₁.ToricClassGroup (amplyEquivClassRatIso hΨ c) x : ℝ) /
        ‖oneParamRatToEuclidean Φ₁ x‖ =
      (scalarDiagPairing ℚ Φ₂.ToricClassGroup c (amplyEquivOneParamRatIso hΨ x) : ℝ) /
        ‖oneParamRatToEuclidean Φ₂ (amplyEquivOneParamRatIso hΨ x)‖ := by
  rw [scalarDiagPairing_amplyEquivClassRatIso,
    norm_oneParamRatToEuclidean_amplyEquivOneParamRatIso]

/-- **Picard rational slope adjunction (`\label{StratAdjunction}`)**: for all `D ∈ Pic(X_{Φ₂})_ℚ`
and `λ ∈ Γ(G₁)_ℚ`, `⟨φ^*(χ_D), λ⟩ / ‖λ‖₁ = ⟨χ_D, φ(λ)⟩ / ‖φ(λ)‖₂`. -/
theorem strat_adjunction_rat (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (D : PicardRat Φ₂)
    (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    (scalarDiagPairing ℚ Φ₁.ToricClassGroup
          (picardToClassRat Φ₁ (amplyEquivPicardRatIso h₁ h₂ hΨ D)) x : ℝ) /
        ‖oneParamRatToEuclidean Φ₁ x‖ =
      (scalarDiagPairing ℚ Φ₂.ToricClassGroup (picardToClassRat Φ₂ D)
          (amplyEquivOneParamRatIso hΨ x) : ℝ) /
        ‖oneParamRatToEuclidean Φ₂ (amplyEquivOneParamRatIso hΨ x)‖ := by
  rw [picardToClassRat_amplyEquivPicardRatIso]
  exact strat_adjunction_class_rat hΨ (picardToClassRat Φ₂ D) x

theorem rAmpleMinSlope_amplyEquivPicardRealIso (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (D : PicardReal Φ₂)
    (x : Φ₁.Ray → ℂ) :
    rAmpleMinSlope Φ₂ D (rayCoordEquiv Ψ x) =
      rAmpleMinSlope Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D) x := by
  let _ := instFintypeFanRay Φ₁; let _ := instFintypeFanRay Φ₂
  let φ := amplyEquivOneParamLinearIsometryEquiv hΨ
  rw [rAmpleMinSlope_def, rAmpleMinSlope_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, ⟨hwC, hw0⟩, rfl⟩
    refine ⟨φ.symm w, ⟨?_, fun h0 ↦ hw0 (by simpa using congrArg φ h0)⟩, ?_⟩
    · rw [← amplyEquivOneParamLinearIsometryEquiv_mem_toricStateCone_iff hΨ,
        ← pointState_rayCoordEquiv]
      change φ (φ.symm w) ∈ _; rwa [φ.apply_symm_apply]
    · exact (strat_adjunction_real h₁ h₂ hΨ D (φ.symm w)).trans (congrArg _ (φ.apply_symm_apply w))
  · rintro ⟨v, ⟨hvC, hv0⟩, rfl⟩
    refine ⟨φ v, ⟨?_, fun h0 ↦ hv0 (φ.injective (by simpa using h0))⟩,
      (strat_adjunction_real h₁ h₂ hΨ D v).symm⟩
    rw [pointState_rayCoordEquiv, amplyEquivOneParamLinearIsometryEquiv_mem_toricStateCone_iff]
    exact hvC

theorem isRampleAdapted_amplyEquivPicardRealIso_iff (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (D : PicardReal Φ₂)
    (x : Φ₁.Ray → ℂ) (v : OneParamEuclidean Φ₁) :
    IsRampleAdapted Φ₂ D (rayCoordEquiv Ψ x) (amplyEquivOneParamLinearIsometryEquiv hΨ v) ↔
      IsRampleAdapted Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D) x v := by
  let _ := instFintypeFanRay Φ₁; let _ := instFintypeFanRay Φ₂
  let φ := amplyEquivOneParamLinearIsometryEquiv hΨ
  simp only [isRampleAdapted_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
    pointState_rayCoordEquiv, amplyEquivOneParamLinearIsometryEquiv_mem_toricStateCone_iff,
    rAmpleMinSlope_amplyEquivPicardRealIso h₁ h₂ hΨ D x, strat_adjunction_real h₁ h₂ hΨ D v]
  exact and_congr_left fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h h0 ↦ h (φ.injective (by simpa using h0))⟩

theorem amplyEquivOneParamLinearIsometryEquiv_mem_toricCandidate_iff (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardReal Φ₂) (x : Φ₁.Ray → ℂ) (v : OneParamEuclidean Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ v ∈
        toricPointCandidateFinset Φ₂ D (rayCoordEquiv Ψ x) ↔
      v ∈ toricPointCandidateFinset Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D) x := by
  let _ := instFintypeFanRay Φ₁; let _ := instFintypeFanRay Φ₂
  let φ := amplyEquivOneParamLinearIsometryEquiv hΨ
  rw [toricPointCandidateFinset_def, toricPointCandidateFinset_def,
    mem_toricCandidateFinset_iff, mem_toricCandidateFinset_iff, pointState_rayCoordEquiv]
  constructor
  · rintro ⟨Z₂, hZ₂, hv₂, hv₂C⟩
    let Z₁ : Finset Φ₁.Ray := Z₂.map Ψ.symm.toEmbedding
    have hZ₁_map : Z₁.map Ψ.toEmbedding = Z₂ := by ext ν; simp [Z₁]
    refine ⟨Z₁, fun ρ hρ ↦ ?_, ?_, ?_⟩
    · have hmem : Ψ ρ ∈ Z₂ := by simpa [Z₁] using hρ
      simpa using hZ₂ hmem
    · apply φ.injective
      rw [map_neg, amplyEquivOneParamLinearIsometryEquiv_orthProj_toricStateSubspace, hZ₁_map,
        amplyEquivOneParamLinearIsometryEquiv_picardRieszDual]
      exact hv₂
    · exact (amplyEquivOneParamLinearIsometryEquiv_mem_toricStateCone_iff hΨ _ _).mp hv₂C
  · rintro ⟨Z₁, hZ₁, hv₁, hv₁C⟩
    refine ⟨Z₁.map Ψ.toEmbedding, Finset.map_subset_map.mpr hZ₁, ?_,
      (amplyEquivOneParamLinearIsometryEquiv_mem_toricStateCone_iff hΨ _ v).mpr hv₁C⟩
    rw [← amplyEquivOneParamLinearIsometryEquiv_picardRieszDual h₁ h₂ hΨ D,
      ← amplyEquivOneParamLinearIsometryEquiv_orthProj_toricStateSubspace, ← map_neg, hv₁]

/-- Exact worst-cocharacter transport under ample equivalence (`main.tex` line 1703):
`φ(λ^{φ^* D}_x) = λ^D_{Ψ(x)}`. -/
theorem amplyEquivOneParamLinearIsometryEquiv_rAmpleWorstCochar (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardReal Φ₂} (hD : D ∈ ampleCone Φ₂)
    {x : Φ₁.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ
        (rAmpleWorstCochar Φ₁ hproj₁
          (amplyEquivPicardRealIso hproj₁.isComplete hproj₂.isComplete hΨ D)
          ((amplyEquivPicardRealIso_mem_ampleCone_iff hproj₁.isComplete hproj₂.isComplete
            hΨ D).mpr hD) hx) =
      rAmpleWorstCochar Φ₂ hproj₂ D hD
        ((rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx) := by
  let h₁ := hproj₁.isComplete; let h₂ := hproj₂.isComplete
  let D₁ := amplyEquivPicardRealIso h₁ h₂ hΨ D
  let hD₁ : D₁ ∈ ampleCone Φ₁ := (amplyEquivPicardRealIso_mem_ampleCone_iff h₁ h₂ hΨ D).mpr hD
  let hx₂ : rayCoordEquiv Ψ x ∈ coxIrrelevantLocus Φ₂ :=
    (rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx
  let v₁ := rAmpleWorstCochar Φ₁ hproj₁ D₁ hD₁ hx
  have hk₁ := kempf_ext_to_R_ample hproj₁ hD₁ hx
  have hk₂ := kempf_ext_to_R_ample hproj₂ hD hx₂
  exact hk₂.1.unique
    ⟨(amplyEquivOneParamLinearIsometryEquiv_mem_toricCandidate_iff h₁ h₂ hΨ D x v₁).mpr hk₁.2.1,
      (isRampleAdapted_amplyEquivPicardRealIso_iff h₁ h₂ hΨ D x v₁).mpr hk₁.2.2.1⟩
    ⟨hk₂.2.1, hk₂.2.2.1⟩

theorem eq_rAmpleWorstCochar_iff_amplyEquiv (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardReal Φ₂} (hD : D ∈ ampleCone Φ₂)
    {x : Φ₁.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ₁) (v : OneParamEuclidean Φ₁) :
    rAmpleWorstCochar Φ₂ hproj₂ D hD ((rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx) =
        amplyEquivOneParamLinearIsometryEquiv hΨ v ↔
      rAmpleWorstCochar Φ₁ hproj₁
          (amplyEquivPicardRealIso hproj₁.isComplete hproj₂.isComplete hΨ D)
          ((amplyEquivPicardRealIso_mem_ampleCone_iff hproj₁.isComplete hproj₂.isComplete
            hΨ D).mpr hD) hx = v := by
  rw [← amplyEquivOneParamLinearIsometryEquiv_rAmpleWorstCochar hproj₁ hproj₂ hΨ hD hx]
  exact (amplyEquivOneParamLinearIsometryEquiv hΨ).injective.eq_iff

theorem amplyEquivOneParamRatIso_rAmpleWorstCocharRat (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardRat Φ₂} (hD : D ∈ ampleConeRat Φ₂)
    {x : Φ₁.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ₁) :
    amplyEquivOneParamRatIso hΨ (rAmpleWorstCocharRat Φ₁ hproj₁
        (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D)
        ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete hproj₂.isComplete
          hΨ D).mpr hD) hx) =
      rAmpleWorstCocharRat Φ₂ hproj₂ D hD
        ((rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx) := by
  apply oneParamRatToEuclidean_injective Φ₂
  rw [← amplyEquivOneParamLinearIsometryEquiv_oneParamRatToEuclidean,
    oneParamRatToEuclidean_rAmpleWorstCocharRat,
    oneParamRatToEuclidean_rAmpleWorstCocharRat]
  have hrew := amplyEquivOneParamLinearIsometryEquiv_rAmpleWorstCochar hproj₁ hproj₂ hΨ
    (mem_ampleConeRat_iff.mp hD) hx
  simpa only [amplyEquivPicardRealIso_picardRatToReal] using hrew

theorem eq_rAmpleWorstCocharRat_iff_amplyEquiv (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardRat Φ₂} (hD : D ∈ ampleConeRat Φ₂)
    {x : Φ₁.Ray → ℂ} (hx : x ∈ coxIrrelevantLocus Φ₁) (u : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    rAmpleWorstCocharRat Φ₂ hproj₂ D hD
          ((rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx) =
        amplyEquivOneParamRatIso hΨ u ↔
      rAmpleWorstCocharRat Φ₁ hproj₁
          (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D)
          ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete hproj₂.isComplete
            hΨ D).mpr hD) hx = u := by
  rw [← amplyEquivOneParamRatIso_rAmpleWorstCocharRat hproj₁ hproj₂ hΨ hD hx]
  exact (amplyEquivOneParamRatIso hΨ).injective.eq_iff

theorem image_rayCoordEquiv_rAmpleStratum (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardReal Φ₂} (hD : D ∈ ampleCone Φ₂)
    (v : OneParamEuclidean Φ₁) :
    rayCoordEquiv Ψ '' rAmpleStratum Φ₁ hproj₁
        (amplyEquivPicardRealIso hproj₁.isComplete hproj₂.isComplete hΨ D)
        ((amplyEquivPicardRealIso_mem_ampleCone_iff hproj₁.isComplete hproj₂.isComplete
          hΨ D).mpr hD) v =
      rAmpleStratum Φ₂ hproj₂ D hD (amplyEquivOneParamLinearIsometryEquiv hΨ v) := by
  ext y; simp only [Set.mem_image, mem_rAmpleStratum_iff]
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact ⟨(rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mpr hx,
      (amplyEquivOneParamLinearIsometryEquiv_rAmpleWorstCochar hproj₁ hproj₂ hΨ hD hx).symm⟩
  · rintro ⟨hy, hwy⟩
    let x := (rayCoordEquiv Ψ).symm y
    have hxy : rayCoordEquiv Ψ x = y := (rayCoordEquiv Ψ).apply_symm_apply y
    have hx : x ∈ coxIrrelevantLocus Φ₁ :=
      (rayCoordEquiv_mem_coxIrrelevantLocus_iff hΨ x).mp (hxy ▸ hy)
    exact ⟨x, ⟨hx, (eq_rAmpleWorstCochar_iff_amplyEquiv hproj₁ hproj₂ hΨ hD hx v).mp
      (by simpa [hxy] using hwy)⟩, hxy⟩

theorem image_rayCoordEquiv_rAmpleStratumRat (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardRat Φ₂} (hD : D ∈ ampleConeRat Φ₂)
    (u : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    rayCoordEquiv Ψ '' rAmpleStratumRat Φ₁ hproj₁
        (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D)
        ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete hproj₂.isComplete
          hΨ D).mpr hD) u =
      rAmpleStratumRat Φ₂ hproj₂ D hD (amplyEquivOneParamRatIso hΨ u) := by
  rw [rAmpleStratumRat_eq_rAmpleStratum, rAmpleStratumRat_eq_rAmpleStratum,
    ← amplyEquivOneParamLinearIsometryEquiv_oneParamRatToEuclidean]
  have himg := image_rayCoordEquiv_rAmpleStratum hproj₁ hproj₂ hΨ
    (mem_ampleConeRat_iff.mp hD) (oneParamRatToEuclidean Φ₁ u)
  simpa only [amplyEquivPicardRealIso_picardRatToReal] using himg

theorem mem_rAmpleFinset_map_iff (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardReal Φ₂} (hD : D ∈ ampleCone Φ₂)
    (v : OneParamEuclidean Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ v ∈ rAmpleFinset Φ₂ hproj₂ D hD ↔
      v ∈ rAmpleFinset Φ₁ hproj₁
        (amplyEquivPicardRealIso hproj₁.isComplete hproj₂.isComplete hΨ D)
        ((amplyEquivPicardRealIso_mem_ampleCone_iff hproj₁.isComplete hproj₂.isComplete
          hΨ D).mpr hD) := by
  rw [← rAmpleStratum_nonempty_iff_mem_rAmpleFinset,
    ← rAmpleStratum_nonempty_iff_mem_rAmpleFinset,
    ← image_rayCoordEquiv_rAmpleStratum hproj₁ hproj₂ hΨ hD v]
  exact Set.image_nonempty

theorem mem_rAmpleFinsetRat_map_iff (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardRat Φ₂} (hD : D ∈ ampleConeRat Φ₂)
    (u : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    amplyEquivOneParamRatIso hΨ u ∈ rAmpleFinsetRat Φ₂ hproj₂ D hD ↔
      u ∈ rAmpleFinsetRat Φ₁ hproj₁
        (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D)
        ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete hproj₂.isComplete
          hΨ D).mpr hD) := by
  rw [mem_rAmpleFinsetRat_iff, mem_rAmpleFinsetRat_iff,
    ← amplyEquivOneParamLinearIsometryEquiv_oneParamRatToEuclidean]
  have hmem := mem_rAmpleFinset_map_iff hproj₁ hproj₂ hΨ
    (mem_ampleConeRat_iff.mp hD) (oneParamRatToEuclidean Φ₁ u)
  simpa only [amplyEquivPicardRealIso_picardRatToReal] using hmem

/-- **Theorem 5.29 (`\label{ToricVSIT}`) — real case**: for amply equivalent projective toric
fans `Φ₁, Φ₂` via `Ψ : Φ₁.Ray ≃ Φ₂.Ray` and `D ∈ ampleCone Φ₂`, the isomorphism
`φ : OneParamEuclidean Φ₁ ≃ₗᵢ[ℝ] OneParamEuclidean Φ₂` induces an equivalence of Zariski
stratifications from `rAmpleHesselinkStratification Φ₁ ... (φ^* D)` (transported along
`rayCoordZariskiHomeomorph Ψ`) to `rAmpleHesselinkStratification Φ₂ ... D`. -/
theorem toric_vsit_adjunction_real (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardReal Φ₂} (hD : D ∈ ampleCone Φ₂) :
    let h₁ := hproj₁.isComplete; let h₂ := hproj₂.isComplete
    let D₁ := amplyEquivPicardRealIso h₁ h₂ hΨ D
    let hD₁ : D₁ ∈ ampleCone Φ₁ := (amplyEquivPicardRealIso_mem_ampleCone_iff h₁ h₂ hΨ D).mpr hD
    let φ := amplyEquivOneParamLinearIsometryEquiv hΨ
    ∃ eFin : rAmpleFinset Φ₁ hproj₁ D₁ hD₁ ≃ rAmpleFinset Φ₂ hproj₂ D hD,
      (∀ v : rAmpleFinset Φ₁ hproj₁ D₁ hD₁, (eFin v).1 = φ v.1) ∧
      (∀ v : OneParamEuclidean Φ₁,
        rAmpleStratum Φ₂ hproj₂ D hD (φ v) = rayCoordEquiv Ψ '' rAmpleStratum Φ₁ hproj₁ D₁ hD₁ v) ∧
      (∀ a a' : Option (rAmpleFinset Φ₁ hproj₁ D₁ hD₁),
        rAmpleStrataLt Φ₂ hproj₂ D hD (a'.map eFin) (a.map eFin) ↔
          rAmpleStrataLt Φ₁ hproj₁ D₁ hD₁ a' a) ∧
      @Stratification.Equivalent (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray) _ _
        (@Stratification.mapHomeomorph _ _ (affineZariskiTopology ℂ Φ₁.Ray)
          (affineZariskiTopology ℂ Φ₂.Ray) _ (rayCoordZariskiHomeomorph Ψ)
          (rAmpleHesselinkStratification Φ₁ hproj₁ D₁ hD₁))
        (rAmpleHesselinkStratification Φ₂ hproj₂ D hD) := by
  intro h₁ h₂ D₁ hD₁ φ
  let _ : TopologicalSpace (Φ₁.Ray → ℂ) := affineZariskiTopology ℂ Φ₁.Ray
  let _ : TopologicalSpace (Φ₂.Ray → ℂ) := affineZariskiTopology ℂ Φ₂.Ray
  let eFin : rAmpleFinset Φ₁ hproj₁ D₁ hD₁ ≃ rAmpleFinset Φ₂ hproj₂ D hD :=
    { toFun := fun v ↦ ⟨φ v.1, (mem_rAmpleFinset_map_iff hproj₁ hproj₂ hΨ hD v.1).mpr v.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1,
        (mem_rAmpleFinset_map_iff hproj₁ hproj₂ hΨ hD (φ.symm w.1)).mp
          (by change φ (φ.symm w.1) ∈ _; rw [φ.apply_symm_apply]; exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  have heFin_val (v : rAmpleFinset Φ₁ hproj₁ D₁ hD₁) : (eFin v).1 = φ v.1 := rfl
  have hord (a a' : Option (rAmpleFinset Φ₁ hproj₁ D₁ hD₁)) :
      rAmpleStrataLt Φ₂ hproj₂ D hD (a'.map eFin) (a.map eFin) ↔
        rAmpleStrataLt Φ₁ hproj₁ D₁ hD₁ a' a := by
    rcases a with _ | v <;> rcases a' with _ | v' <;>
      simp only [Option.map_none, Option.map_some, rAmpleStrataLt_none,
        rAmpleStrataLt_none_some, rAmpleStrataLt_some_some, heFin_val, φ,
        norm_amplyEquivOneParamLinearIsometryEquiv hΨ]
  refine ⟨eFin, heFin_val, fun v ↦ (image_rayCoordEquiv_rAmpleStratum hproj₁ hproj₂ hΨ hD v).symm,
    hord, ?_⟩
  rw [Stratification.mapHomeomorph_equivalent_iff]
  refine ⟨eFin.optionCongr, fun o ↦ ?_, fun a a' ↦ by
    simpa only [Equiv.optionCongr_apply, rAmpleHesselinkStratification_lt_apply] using hord a a'⟩
  rcases o with _ | v
  · simp only [Equiv.optionCongr_apply, Option.map_none,
      rAmpleHesselinkStratification_stratum_none, coe_rayCoordZariskiHomeomorph]
    exact (image_rayCoordEquiv_compl_coxIrrelevantLocus hΨ).symm
  · simp only [Equiv.optionCongr_apply, Option.map_some,
      rAmpleHesselinkStratification_stratum_some, coe_rayCoordZariskiHomeomorph, heFin_val]
    exact (image_rayCoordEquiv_rAmpleStratum hproj₁ hproj₂ hΨ hD v.1).symm

/-- **Theorem 5.29 (`\label{ToricVSIT}`) — rational case**: for amply equivalent projective
toric fans `Φ₁, Φ₂` via `Ψ : Φ₁.Ray ≃ Φ₂.Ray` and `D ∈ ampleConeRat Φ₂`, the rational
cocharacter isomorphism `φ : ℚ ⊗[ℤ] Γ(G₁) ≃ₗ[ℚ] ℚ ⊗[ℤ] Γ(G₂)` induces an equivalence of
Zariski stratifications from `rAmpleHesselinkStratificationRat Φ₁ ... (φ^* D)` (transported along
`rayCoordZariskiHomeomorph Ψ`) to `rAmpleHesselinkStratificationRat Φ₂ ... D`. -/
theorem toric_vsit_adjunction_rat (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D : PicardRat Φ₂} (hD : D ∈ ampleConeRat Φ₂) :
    let h₁ := hproj₁.isComplete; let h₂ := hproj₂.isComplete
    let D₁ := amplyEquivPicardRatIso h₁ h₂ hΨ D
    let hD₁ : D₁ ∈ ampleConeRat Φ₁ :=
      (amplyEquivPicardRatIso_mem_ampleConeRat_iff h₁ h₂ hΨ D).mpr hD
    let φQ := amplyEquivOneParamRatIso hΨ
    ∃ eFin : rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁ ≃ rAmpleFinsetRat Φ₂ hproj₂ D hD,
      (∀ u : rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁, (eFin u).1 = φQ u.1) ∧
      (∀ u : ℚ ⊗[ℤ] OneParamSubgroup Φ₁,
        rAmpleStratumRat Φ₂ hproj₂ D hD (φQ u) =
          rayCoordEquiv Ψ '' rAmpleStratumRat Φ₁ hproj₁ D₁ hD₁ u) ∧
      (∀ a a' : Option (rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁),
        rAmpleStrataLtRat Φ₂ hproj₂ D hD (a'.map eFin) (a.map eFin) ↔
          rAmpleStrataLtRat Φ₁ hproj₁ D₁ hD₁ a' a) ∧
      @Stratification.Equivalent (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray) _ _
        (@Stratification.mapHomeomorph _ _ (affineZariskiTopology ℂ Φ₁.Ray)
          (affineZariskiTopology ℂ Φ₂.Ray) _ (rayCoordZariskiHomeomorph Ψ)
          (rAmpleHesselinkStratificationRat Φ₁ hproj₁ D₁ hD₁))
        (rAmpleHesselinkStratificationRat Φ₂ hproj₂ D hD) := by
  intro h₁ h₂ D₁ hD₁ φQ
  let _ : TopologicalSpace (Φ₁.Ray → ℂ) := affineZariskiTopology ℂ Φ₁.Ray
  let _ : TopologicalSpace (Φ₂.Ray → ℂ) := affineZariskiTopology ℂ Φ₂.Ray
  let eFin : rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁ ≃ rAmpleFinsetRat Φ₂ hproj₂ D hD :=
    { toFun := fun u ↦ ⟨φQ u.1, (mem_rAmpleFinsetRat_map_iff hproj₁ hproj₂ hΨ hD u.1).mpr u.2⟩
      invFun := fun w ↦ ⟨φQ.symm w.1,
        (mem_rAmpleFinsetRat_map_iff hproj₁ hproj₂ hΨ hD (φQ.symm w.1)).mp
          (by change φQ (φQ.symm w.1) ∈ _; rw [φQ.apply_symm_apply]; exact w.2)⟩
      left_inv := fun u ↦ Subtype.ext (φQ.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (φQ.apply_symm_apply w.1) }
  have heFin_val (u : rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁) : (eFin u).1 = φQ u.1 := rfl
  have hord (a a' : Option (rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁)) :
      rAmpleStrataLtRat Φ₂ hproj₂ D hD (a'.map eFin) (a.map eFin) ↔
        rAmpleStrataLtRat Φ₁ hproj₁ D₁ hD₁ a' a := by
    rcases a with _ | u <;> rcases a' with _ | u' <;>
      simp only [Option.map_none, Option.map_some, rAmpleStrataLtRat_none,
        rAmpleStrataLtRat_none_some, rAmpleStrataLtRat_some_some, heFin_val, φQ,
        norm_oneParamRatToEuclidean_amplyEquivOneParamRatIso hΨ]
  refine ⟨eFin, heFin_val,
    fun u ↦ (image_rayCoordEquiv_rAmpleStratumRat hproj₁ hproj₂ hΨ hD u).symm, hord, ?_⟩
  rw [Stratification.mapHomeomorph_equivalent_iff]
  refine ⟨eFin.optionCongr, fun o ↦ ?_, fun a a' ↦ by
    simpa only [Equiv.optionCongr_apply, rAmpleHesselinkStratificationRat_lt_apply] using hord a a'⟩
  rcases o with _ | u
  · simp only [Equiv.optionCongr_apply, Option.map_none,
      rAmpleHesselinkStratificationRat_stratum_none, coe_rayCoordZariskiHomeomorph]
    exact (image_rayCoordEquiv_compl_coxIrrelevantLocus hΨ).symm
  · simp only [Equiv.optionCongr_apply, Option.map_some,
      rAmpleHesselinkStratificationRat_stratum_some, coe_rayCoordZariskiHomeomorph, heFin_val]
    exact (image_rayCoordEquiv_rAmpleStratumRat hproj₁ hproj₂ hΨ hD u.1).symm

/-- **SIT-equivalence invariance under ample equivalence**: `φ^*(D₁)` and `φ^*(D₂)` are
SIT-equivalent for `Φ₁` if and only if `D₁` and `D₂` are SIT-equivalent for `Φ₂`. -/
theorem areRampleSITEquivalent_amplyEquiv_iff (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D₁ D₂ : PicardReal Φ₂} (hD₁ : D₁ ∈ ampleCone Φ₂)
    (hD₂ : D₂ ∈ ampleCone Φ₂) :
    AreRampleSITEquivalent Φ₁ hproj₁
        ((amplyEquivPicardRealIso_mem_ampleCone_iff hproj₁.isComplete hproj₂.isComplete hΨ D₁).mpr
          hD₁)
        ((amplyEquivPicardRealIso_mem_ampleCone_iff hproj₁.isComplete hproj₂.isComplete hΨ D₂).mpr
          hD₂) ↔
      AreRampleSITEquivalent Φ₂ hproj₂ hD₁ hD₂ := by
  let _ : TopologicalSpace (Φ₁.Ray → ℂ) := affineZariskiTopology ℂ Φ₁.Ray
  let _ : TopologicalSpace (Φ₂.Ray → ℂ) := affineZariskiTopology ℂ Φ₂.Ray
  let h := rayCoordZariskiHomeomorph Ψ
  obtain ⟨-, -, -, -, heq₁⟩ := toric_vsit_adjunction_real hproj₁ hproj₂ hΨ hD₁
  obtain ⟨-, -, -, -, heq₂⟩ := toric_vsit_adjunction_real hproj₁ hproj₂ hΨ hD₂
  rw [areRampleSITEquivalent_iff, areRampleSITEquivalent_iff,
    ← Stratification.equivalent_mapHomeomorph_iff h]
  exact ⟨fun hm ↦ heq₁.symm.trans (hm.trans heq₂), fun hs ↦ heq₁.trans (hs.trans heq₂.symm)⟩

/-- Rational SIT-equivalence invariance under ample equivalence. -/
theorem areRampleSITEquivalent_amplyEquiv_rat_iff (hproj₁ : IsProjectiveToricFan Φ₁)
    (hproj₂ : IsProjectiveToricFan Φ₂) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {D₁ D₂ : PicardRat Φ₂} (hD₁ : D₁ ∈ ampleConeRat Φ₂)
    (hD₂ : D₂ ∈ ampleConeRat Φ₂) :
    AreRampleSITEquivalent Φ₁ hproj₁
        (D₁ := picardRatToReal Φ₁
          (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D₁))
        (D₂ := picardRatToReal Φ₁
          (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D₂))
        (mem_ampleConeRat_iff.mp ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete
          hproj₂.isComplete hΨ D₁).mpr hD₁))
        (mem_ampleConeRat_iff.mp ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete
          hproj₂.isComplete hΨ D₂).mpr hD₂)) ↔
      AreRampleSITEquivalent Φ₂ hproj₂ (D₁ := picardRatToReal Φ₂ D₁) (D₂ := picardRatToReal Φ₂ D₂)
        (mem_ampleConeRat_iff.mp hD₁) (mem_ampleConeRat_iff.mp hD₂) := by
  simpa only [amplyEquivPicardRealIso_picardRatToReal] using
    areRampleSITEquivalent_amplyEquiv_iff hproj₁ hproj₂ hΨ (D₁ := picardRatToReal Φ₂ D₁)
      (D₂ := picardRatToReal Φ₂ D₂) (mem_ampleConeRat_iff.mp hD₁) (mem_ampleConeRat_iff.mp hD₂)

/-- **Theorem C (`\label{thmC}`)**: for amply equivalent projective toric fans `Φ₁, Φ₂` via
`Ψ : Φ₁.Ray ≃ Φ₂.Ray`, both the rational (`ℚ`) and real (`ℝ`) VSIT adjunctions hold via the
explicit stratum-index adjunction assignment `S^{φ^*(χ_D)}_λ ↦ S^{χ_D}_{φ(λ)}`, and
SIT-equivalence is preserved by `amplyEquivPicardRatIso` / `amplyEquivPicardRealIso`. -/
theorem theorem_C (hproj₁ : IsProjectiveToricFan Φ₁) (hproj₂ : IsProjectiveToricFan Φ₂)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    let h₁ := hproj₁.isComplete; let h₂ := hproj₂.isComplete
    (∀ (D : PicardRat Φ₂) (hD : D ∈ ampleConeRat Φ₂),
      let D₁ := amplyEquivPicardRatIso h₁ h₂ hΨ D; let φQ := amplyEquivOneParamRatIso hΨ
      let hD₁ := (amplyEquivPicardRatIso_mem_ampleConeRat_iff h₁ h₂ hΨ D).mpr hD
      ∃ eFin : rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁ ≃ rAmpleFinsetRat Φ₂ hproj₂ D hD,
        (∀ u, (eFin u).1 = φQ u.1) ∧
        (∀ u, rAmpleStratumRat Φ₂ hproj₂ D hD (φQ u) =
          rayCoordEquiv Ψ '' rAmpleStratumRat Φ₁ hproj₁ D₁ hD₁ u) ∧
        (∀ a a' : Option (rAmpleFinsetRat Φ₁ hproj₁ D₁ hD₁),
          rAmpleStrataLtRat Φ₂ hproj₂ D hD (a'.map eFin) (a.map eFin) ↔
            rAmpleStrataLtRat Φ₁ hproj₁ D₁ hD₁ a' a) ∧
        @Stratification.Equivalent (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray) _ _
          (@Stratification.mapHomeomorph _ _ (affineZariskiTopology ℂ Φ₁.Ray)
            (affineZariskiTopology ℂ Φ₂.Ray) _ (rayCoordZariskiHomeomorph Ψ)
            (rAmpleHesselinkStratificationRat Φ₁ hproj₁ D₁ hD₁))
          (rAmpleHesselinkStratificationRat Φ₂ hproj₂ D hD)) ∧
    (∀ (D : PicardReal Φ₂) (hD : D ∈ ampleCone Φ₂),
      let D₁ := amplyEquivPicardRealIso h₁ h₂ hΨ D
      let hD₁ := (amplyEquivPicardRealIso_mem_ampleCone_iff h₁ h₂ hΨ D).mpr hD
      let φ := amplyEquivOneParamLinearIsometryEquiv hΨ
      ∃ eFin : rAmpleFinset Φ₁ hproj₁ D₁ hD₁ ≃ rAmpleFinset Φ₂ hproj₂ D hD,
        (∀ v, (eFin v).1 = φ v.1) ∧
        (∀ v, rAmpleStratum Φ₂ hproj₂ D hD (φ v) =
          rayCoordEquiv Ψ '' rAmpleStratum Φ₁ hproj₁ D₁ hD₁ v) ∧
        (∀ a a' : Option (rAmpleFinset Φ₁ hproj₁ D₁ hD₁),
          rAmpleStrataLt Φ₂ hproj₂ D hD (a'.map eFin) (a.map eFin) ↔
            rAmpleStrataLt Φ₁ hproj₁ D₁ hD₁ a' a) ∧
        @Stratification.Equivalent (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray) _ _
          (@Stratification.mapHomeomorph _ _ (affineZariskiTopology ℂ Φ₁.Ray)
            (affineZariskiTopology ℂ Φ₂.Ray) _ (rayCoordZariskiHomeomorph Ψ)
            (rAmpleHesselinkStratification Φ₁ hproj₁ D₁ hD₁))
          (rAmpleHesselinkStratification Φ₂ hproj₂ D hD)) ∧
    (∀ (D₁ D₂ : PicardReal Φ₂) (hD₁ : D₁ ∈ ampleCone Φ₂) (hD₂ : D₂ ∈ ampleCone Φ₂),
      AreRampleSITEquivalent Φ₁ hproj₁
          ((amplyEquivPicardRealIso_mem_ampleCone_iff h₁ h₂ hΨ D₁).mpr hD₁)
          ((amplyEquivPicardRealIso_mem_ampleCone_iff h₁ h₂ hΨ D₂).mpr hD₂) ↔
        AreRampleSITEquivalent Φ₂ hproj₂ hD₁ hD₂) :=
  ⟨fun _ hD ↦ toric_vsit_adjunction_rat hproj₁ hproj₂ hΨ hD,
    fun _ hD ↦ toric_vsit_adjunction_real hproj₁ hproj₂ hΨ hD,
    fun _ _ hD₁ hD₂ ↦ areRampleSITEquivalent_amplyEquiv_iff hproj₁ hproj₂ hΨ hD₁ hD₂⟩

end VSITAdjunction

/-! ### 4. Topological Properties of the Strata (§5.5.2, Thm. 5.31, Cor. 5.32, Cor. 5.33) -/

section TopologicalProperties

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

theorem primitiveCollectionLocus_eq_coordZeroLocus (Φ : Fan i) (C : Finset Φ.Ray) :
    primitiveCollectionLocus Φ C = coordZeroLocus C := by ext x; simp

/-- `rAmpleStratum Φ hproj D hD v` packaged as an open subset of `realLimitSubmodule`, carrying
its canonical smooth complex and real manifold structures. -/
def rAmpleStratumOpens (Φ : Fan i) (hproj : IsProjectiveToricFan Φ) (D : PicardReal Φ)
    (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) :
    TopologicalSpace.Opens
      (realLimitSubmodule (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight v) :=
  let hΓ := isIntegralLattice_oneParamToEuclidean Φ
  ⟨(Subtype.val : realLimitSubmodule hΓ Φ.coxRayWeight v → (Φ.Ray → ℂ)) ⁻¹'
      rAmpleStratum Φ hproj D hD v, by
    classical
    rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v]
    rcases (realFunctionalStratum hΓ Φ.coxRayWeight
        (picardRealFunctional Φ D) v).eq_empty_or_nonempty with hemp | hv
    · simp [hemp]
    · exact (realFunctionalStratum_structure hv).2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every `rAmpleStratumOpens` carries canonical smooth complex and real manifold structures. -/
theorem isManifold_rAmpleStratumOpens (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) (v : OneParamEuclidean Φ) :
    let hΓ := isIntegralLattice_oneParamToEuclidean Φ
    IsManifold 𝓘(ℂ, realLimitSubmodule hΓ Φ.coxRayWeight v) ∞
        (rAmpleStratumOpens Φ hproj D hD v) ∧
      IsManifold 𝓘(ℝ, realLimitSubmodule hΓ Φ.coxRayWeight v) ∞
        (rAmpleStratumOpens Φ hproj D hD v) :=
  ⟨inferInstance, inferInstance⟩

private lemma isOpen_closure_preimage_of_eq {X : Type*} [TopologicalSpace X] {A B Z : Set X}
    (hAB : A = B) (hBZ : closure B = Z) (hopen : IsOpen ((Subtype.val : Z → X) ⁻¹' B)) :
    IsOpen ((Subtype.val : closure A → X) ⁻¹' A) := by
  subst hAB; subst hBZ; exact hopen

/-- Explicit structural theorem for every `ℝ`-ample Hesselink stratum `S^{χ_D}_v`
(`v ∈ rAmpleFinset Φ hproj D hD`), supplying the exact maximal coordinate state, transversal
complement formula, Zariski closure, Zariski openness inside its Zariski closure, Zariski
irreducibility, and smooth manifold structure (**Theorem 5.31**, `\label{toric_quotient_strata}`).
-/
theorem toric_quotient_strata_explicit {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {v : OneParamEuclidean Φ}
    (hv : v ∈ rAmpleFinset Φ hproj D hD) :
    let _ := instFintypeFanRay Φ
    let hΓ := isIntegralLattice_oneParamToEuclidean Φ
    let w := Φ.coxRayWeight; let f := picardRealFunctional Φ D
    let S' : Finset Φ.Ray := Finset.univ \ realMaxState hΓ w v
    let ℛ : Finset (Finset Φ.Ray) :=
      stateTransversals (realMaxState hΓ w v) (realMinStates hΓ w f v)
    (IsManifold 𝓘(ℂ, realLimitSubmodule hΓ w v) ∞ (rAmpleStratumOpens Φ hproj D hD v) ∧
      IsManifold 𝓘(ℝ, realLimitSubmodule hΓ w v) ∞ (rAmpleStratumOpens Φ hproj D hD v)) ∧
    @IsIrreducible (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) ∧
    @IsOpen (@closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v))
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ Φ.Ray))
      ((Subtype.val : _ → (Φ.Ray → ℂ)) ⁻¹' rAmpleStratum Φ hproj D hD v) ∧
    @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) =
      coordZeroLocus S' ∧
    rAmpleStratum Φ hproj D hD v = coordZeroLocus S' \ (⋃ R ∈ ℛ, coordZeroLocus R) ∧
    (∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ C ⊆ S') ∧
    (∀ R ∈ ℛ, R ⊆ Finset.univ \ S' ∧ R.Nonempty) := by
  classical
  let _ := instFintypeFanRay Φ; let hΓ := isIntegralLattice_oneParamToEuclidean Φ
  let w := Φ.coxRayWeight; let f := picardRealFunctional Φ D
  let S' : Finset Φ.Ray := Finset.univ \ realMaxState hΓ w v
  let ℛ : Finset (Finset Φ.Ray) :=
    stateTransversals (realMaxState hΓ w v) (realMinStates hΓ w f v)
  have hne : (realFunctionalStratum hΓ w f v).Nonempty := rAmpleStratum_eq_realFunctionalStratum Φ
    hproj hD v ▸ rAmpleStratum_nonempty_iff_mem_rAmpleFinset.mpr hv
  rcases realFunctionalStratum_structure hne with
    ⟨-, -, -, -, -, heq_diff, htrans, hZar_sub, -, hcl, hirr, -⟩
  have hcl_str : @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD v) = coordZeroLocus S' := by
    rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v, hcl,
      ← coordZeroLocus_compl_realMaxState hΓ w v]
  have hdiff_str : rAmpleStratum Φ hproj D hD v =
      coordZeroLocus S' \ (⋃ R ∈ ℛ, coordZeroLocus R) := by
    rw [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v, heq_diff,
      ← coordZeroLocus_compl_realMaxState hΓ w v]
  have hopen_cl : @IsOpen (@closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
        (rAmpleStratum Φ hproj D hD v))
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ Φ.Ray))
      ((Subtype.val : _ → (Φ.Ray → ℂ)) ⁻¹' rAmpleStratum Φ hproj D hD v) :=
    @isOpen_closure_preimage_of_eq (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) _ _ _
      (rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v) hcl hZar_sub
  have hex_prim : ∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ C ⊆ S' := by
    let x₀ : Φ.Ray → ℂ := stateIndicator (realMaxState hΓ w v)
    have hx₀_S' : x₀ ∈ coordZeroLocus S' := (mem_coordZeroLocus_iff).mpr fun ρ hρ ↦
      stateIndicator_apply_of_notMem (Finset.mem_sdiff.mp hρ).2
    have hx₀_Z : x₀ ∈ coxIrrelevantLocus Φ :=
      (@closure_minimal _ (affineZariskiTopology ℂ Φ.Ray) _ _
        (rAmpleStratum_subset_coxIrrelevantLocus Φ hproj D hD v)
        (isClosed_affineZariski_coxIrrelevantLocus Φ)) (hcl_str ▸ hx₀_S')
    rw [coxIrrelevantLocus_eq_iUnion_primitiveCollection] at hx₀_Z
    obtain ⟨C, hC, hx₀C⟩ := by simpa only [Set.mem_iUnion] using hx₀_Z
    refine ⟨C, hC, fun ρ hρC ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ ρ, fun hρM ↦ ?_⟩⟩
    exact one_ne_zero ((stateIndicator_apply_of_mem hρM).symm.trans
      ((mem_primitiveCollectionLocus_iff Φ C x₀).mp hx₀C ρ hρC))
  have htrans' : ∀ R ∈ ℛ, R ⊆ Finset.univ \ S' ∧ R.Nonempty := fun R hR ↦
    ⟨fun ρ hρR ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ ρ,
      fun hρS' ↦ (Finset.mem_sdiff.mp hρS').2 ((htrans R hR).1 hρR)⟩, (htrans R hR).2⟩
  refine ⟨isManifold_rAmpleStratumOpens Φ hproj D hD v, ?_, hopen_cl, hcl_str, hdiff_str, hex_prim,
    htrans'⟩; rwa [rAmpleStratum_eq_realFunctionalStratum Φ hproj hD v]

/-- **Theorem 5.31 (`\label{toric_quotient_strata}`)**: for a projective toric fan `Φ`,
`D ∈ ampleCone Φ`, and `v ∈ rAmpleFinset Φ hproj D hD`, the stratum `S^{χ_D}_v` is smooth,
Zariski irreducible, Zariski open inside its Zariski closure, and has the form
`V(S') \ ⋃ R ∈ ℛ, V(R)` where `S' ⊆ Φ(1)` contains a primitive collection and every `R ∈ ℛ`
is a nonempty subset of `Φ(1) \ S'`. -/
theorem toric_quotient_strata {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) {v : OneParamEuclidean Φ} (hv : v ∈ rAmpleFinset Φ hproj D hD) :
    let _ := instFintypeFanRay Φ
    let hΓ := isIntegralLattice_oneParamToEuclidean Φ
    (IsManifold 𝓘(ℂ, realLimitSubmodule hΓ Φ.coxRayWeight v) ∞
        (rAmpleStratumOpens Φ hproj D hD v) ∧
      IsManifold 𝓘(ℝ, realLimitSubmodule hΓ Φ.coxRayWeight v) ∞
        (rAmpleStratumOpens Φ hproj D hD v)) ∧
    @IsIrreducible (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) ∧
    @IsOpen (@closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v))
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ Φ.Ray))
      ((Subtype.val : _ → (Φ.Ray → ℂ)) ⁻¹' rAmpleStratum Φ hproj D hD v) ∧
    ∃ (S' : Finset Φ.Ray) (ℛ : Finset (Finset Φ.Ray)),
      (∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ C ⊆ S') ∧
      (∀ R ∈ ℛ, R ⊆ Finset.univ \ S' ∧ R.Nonempty) ∧
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) =
        coordZeroLocus S' ∧
      rAmpleStratum Φ hproj D hD v = coordZeroLocus S' \ (⋃ R ∈ ℛ, coordZeroLocus R) := by
  let _ := instFintypeFanRay Φ
  have h := toric_quotient_strata_explicit hproj hD hv
  exact ⟨h.1, h.2.1, h.2.2.1, _, _, h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The canonical worst cocharacter `λ_C = λ^D_{Φ(1) \ C}` attached to a primitive collection `C`
of `Φ` and `D ∈ ampleCone Φ` (Corollary 5.32). -/
noncomputable def rAmplePrimCollectionWorstCochar (Φ : Fan i) (hproj : IsProjectiveToricFan Φ)
    (D : PicardReal Φ) (hD : D ∈ ampleCone Φ) {C : Finset Φ.Ray}
    (hC : Φ.IsPrimitiveCollection C) : OneParamEuclidean Φ :=
  let _ := instFintypeFanRay Φ
  let S₀ : Finset Φ.Ray := Finset.univ \ C
  rAmpleStateWorstCochar Φ hproj D hD
    (mem_unstableStateFinset_iff.mpr ⟨C, hC, Finset.sdiff_disjoint⟩ : S₀ ∈ unstableStateFinset Φ)

theorem rAmplePrimCollectionWorstCochar_mem_rAmpleFinset {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C) :
    rAmplePrimCollectionWorstCochar Φ hproj D hD hC ∈ rAmpleFinset Φ hproj D hD := by
  let _ := instFintypeFanRay Φ
  let S₀ : Finset Φ.Ray := Finset.univ \ C
  exact mem_rAmpleFinset_iff.mpr
    ⟨S₀, mem_unstableStateFinset_iff.mpr ⟨C, hC, Finset.sdiff_disjoint⟩, rfl⟩

theorem closure_rAmpleStratum_primCollectionWorstCochar {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    {C : Finset Φ.Ray} (hC : Φ.IsPrimitiveCollection C) :
    @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
        (rAmpleStratum Φ hproj D hD (rAmplePrimCollectionWorstCochar Φ hproj D hD hC)) =
      primitiveCollectionLocus Φ C := by
  classical
  let _ := instFintypeFanRay Φ; let S₀ : Finset Φ.Ray := Finset.univ \ C
  have hS₀ : S₀ ∈ unstableStateFinset Φ :=
    mem_unstableStateFinset_iff.mpr ⟨C, hC, Finset.sdiff_disjoint⟩
  let vC := rAmplePrimCollectionWorstCochar Φ hproj D hD hC
  have hvC_fin : vC ∈ rAmpleFinset Φ hproj D hD :=
    rAmplePrimCollectionWorstCochar_mem_rAmpleFinset hproj hD hC
  have hsub_state : stateStratum S₀ ⊆ rAmpleStratum Φ hproj D hD vC := fun y hy ↦ by
    have hSy := mem_stateStratum_iff.mp hy
    have hyZ := mem_coxIrrelevantLocus_iff_pointState_mem.mpr (hSy ▸ hS₀)
    exact mem_rAmpleStratum_iff.mpr
      ⟨hyZ, rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hyZ hS₀ hSy⟩
  have hsub_prim : primitiveCollectionLocus Φ C ⊆
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD vC) := by
    have hcl_sub := @closure_mono (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) _ _ hsub_state
    rw [closure_affineZariski_stateStratum S₀,
      show Finset.univ \ S₀ = C by ext ρ; simp [S₀],
      ← primitiveCollectionLocus_eq_coordZeroLocus] at hcl_sub
    exact hcl_sub
  obtain ⟨-, -, -, S', -, ⟨C', hC', hC'sub⟩, -, hcl_eq, -⟩ :=
    toric_quotient_strata hproj hD hvC_fin
  have hsub_prim' : @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD vC) ⊆ primitiveCollectionLocus Φ C' := by
    rw [hcl_eq, primitiveCollectionLocus_eq_coordZeroLocus]
    exact fun _ hx ↦ mem_coordZeroLocus_iff.mpr fun ρ hρ ↦
      mem_coordZeroLocus_iff.mp hx ρ (hC'sub hρ)
  have hCC' : C = C' := by_contra fun hne ↦
    not_subset_primitiveCollectionLocus_of_ne hC hC' hne (hsub_prim.trans hsub_prim')
  rw [← hCC'] at hsub_prim'; exact Subset.antisymm hsub_prim' hsub_prim

/-- **Corollary 5.32 (`\label{closure_strata_primitive_collection}`)**: for every `D ∈ ampleCone Φ`
and every primitive collection `C` of `Φ`, there exists a unique `v_C ∈ rAmpleFinset Φ hproj D hD`
(namely `rAmplePrimCollectionWorstCochar Φ hproj D hD hC`) such that
`closure_Z (rAmpleStratum Φ hproj D hD v_C) = primitiveCollectionLocus Φ C`. -/
theorem closure_strata_primitive_collection {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {C : Finset Φ.Ray}
    (hC : Φ.IsPrimitiveCollection C) :
    ∃! v : OneParamEuclidean Φ, v ∈ rAmpleFinset Φ hproj D hD ∧
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
        (rAmpleStratum Φ hproj D hD v) = primitiveCollectionLocus Φ C := by
  refine ⟨rAmplePrimCollectionWorstCochar Φ hproj D hD hC,
    ⟨rAmplePrimCollectionWorstCochar_mem_rAmpleFinset hproj hD hC,
      closure_rAmpleStratum_primCollectionWorstCochar hproj hD hC⟩, ?_⟩
  rintro v ⟨hv_fin, hv_cl⟩
  by_contra hne
  let vC := rAmplePrimCollectionWorstCochar Φ hproj D hD hC
  have hclC := closure_rAmpleStratum_primCollectionWorstCochar hproj hD hC
  obtain ⟨z, hz⟩ := rAmpleStratum_nonempty_iff_mem_rAmpleFinset.mpr hv_fin
  obtain ⟨zC, hzC⟩ := rAmpleStratum_nonempty_iff_mem_rAmpleFinset.mpr
    (rAmplePrimCollectionWorstCochar_mem_rAmpleFinset hproj hD hC)
  have hz_clC : z ∈ @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD vC) :=
    by rw [hclC, ← hv_cl]; exact @subset_closure _ (affineZariskiTopology ℂ Φ.Ray) _ z hz
  have hzC_cl : zC ∈ @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
      (rAmpleStratum Φ hproj D hD v) :=
    by rw [hv_cl, ← hclC]; exact @subset_closure _ (affineZariskiTopology ℂ Φ.Ray) _ zC hzC
  exact (rAmpleStratum_closure_inter_imp_norm_lt hproj hD hne hz hz_clC).asymm
    (rAmpleStratum_closure_inter_imp_norm_lt hproj hD (Ne.symm hne) hzC hzC_cl)

/-- **Corollary 5.33 (`\label{toric_strata_intersection}`)**: for a projective toric fan `Φ`
and `D ∈ ampleCone Φ`, the intersection of the Zariski closures of all strata, as well as the
intersection over the strata attached to primitive collections, equals the origin `{0}`. -/
theorem toric_strata_intersection {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) :
    {(0 : Φ.Ray → ℂ)} =
      ⋂ v ∈ rAmpleFinset Φ hproj D hD,
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) ∧
    (⋂ v ∈ rAmpleFinset Φ hproj D hD,
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v)) =
      ⋂ (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C),
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
          (rAmpleStratum Φ hproj D hD (rAmplePrimCollectionWorstCochar Φ hproj D hD hC)) := by
  let _ := instFintypeFanRay Φ
  have h0_mem : (0 : Φ.Ray → ℂ) ∈ ⋂ v ∈ rAmpleFinset Φ hproj D hD,
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) :=
    Set.mem_iInter₂.mpr fun v hv ↦ by
      obtain ⟨-, -, -, S', -, -, -, hcl_eq, -⟩ := toric_quotient_strata hproj hD hv
      exact hcl_eq ▸ mem_coordZeroLocus_iff.mpr fun _ _ ↦ rfl
  have hsub_prim : (⋂ v ∈ rAmpleFinset Φ hproj D hD,
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v)) ⊆
      ⋂ (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C),
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
          (rAmpleStratum Φ hproj D hD (rAmplePrimCollectionWorstCochar Φ hproj D hD hC)) :=
    fun _ hx ↦ Set.mem_iInter₂.mpr fun C hC ↦
      Set.mem_iInter₂.mp hx _ (rAmplePrimCollectionWorstCochar_mem_rAmpleFinset hproj hD hC)
  have hprim_sub_0 : (⋂ (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C),
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
        (rAmpleStratum Φ hproj D hD (rAmplePrimCollectionWorstCochar Φ hproj D hD hC))) ⊆
      {(0 : Φ.Ray → ℂ)} := fun x hx ↦ Set.mem_singleton_iff.mpr <| funext fun ρ ↦ by
    obtain ⟨C, hC, hρC⟩ := exists_isPrimitiveCollection_mem hproj.isComplete ρ
    have hxC := Set.mem_iInter₂.mp hx C hC
    rw [closure_rAmpleStratum_primCollectionWorstCochar hproj hD hC,
      mem_primitiveCollectionLocus_iff] at hxC
    exact hxC ρ hρC
  have hall_eq : ⋂ v ∈ rAmpleFinset Φ hproj D hD,
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) =
      {(0 : Φ.Ray → ℂ)} :=
    Subset.antisymm (hsub_prim.trans hprim_sub_0) (Set.singleton_subset_iff.mpr h0_mem)
  exact ⟨hall_eq.symm, hall_eq.trans (Subset.antisymm hprim_sub_0 (hall_eq ▸ hsub_prim)).symm⟩

/-- Variant of **Corollary 5.33** parameterized by any choice `vPrim` satisfying Corollary 5.32. -/
theorem toric_strata_intersection_of_choice {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    (vPrim : ∀ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C → OneParamEuclidean Φ)
    (hvPrim : ∀ C (hC : Φ.IsPrimitiveCollection C), vPrim C hC ∈ rAmpleFinset Φ hproj D hD ∧
      @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
        (rAmpleStratum Φ hproj D hD (vPrim C hC)) = primitiveCollectionLocus Φ C) :
    {(0 : Φ.Ray → ℂ)} =
      ⋂ v ∈ rAmpleFinset Φ hproj D hD,
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v) ∧
    (⋂ v ∈ rAmpleFinset Φ hproj D hD,
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray) (rAmpleStratum Φ hproj D hD v)) =
      ⋂ (C : Finset Φ.Ray) (hC : Φ.IsPrimitiveCollection C),
        @closure (Φ.Ray → ℂ) (affineZariskiTopology ℂ Φ.Ray)
          (rAmpleStratum Φ hproj D hD (vPrim C hC)) := by
  have heq : ∀ C (hC : Φ.IsPrimitiveCollection C),
      vPrim C hC = rAmplePrimCollectionWorstCochar Φ hproj D hD hC := fun C hC ↦
    (closure_strata_primitive_collection hproj hD hC).unique (hvPrim C hC)
      ⟨rAmplePrimCollectionWorstCochar_mem_rAmpleFinset hproj hD hC,
        closure_rAmpleStratum_primCollectionWorstCochar hproj hD hC⟩
  have h := toric_strata_intersection hproj hD
  refine ⟨h.1, h.2.trans (Set.iInter₂_congr fun C hC ↦ ?_)⟩
  rw [heq C hC]

end TopologicalProperties

/-! ### 5. Joint Non-Vacuity Witness on `(stdProjPlane, chengSingularProjPlaneFan)` -/

section NonVacuityWitness

private lemma mem_planarCyclicMaxCone_ray_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (k j : Fin c) :
    (planarCyclicFanRayEquiv h j).toCone.1 ≤ planarCyclicMaxCone r k ↔
      j = k ∨ j = cyclicNext k := by
  constructor
  · intro hle
    by_contra hnot
    rw [not_or] at hnot
    have hmem : intCastVec (r j) ∈ planarCyclicMaxCone r k := by
      have hm := (planarCyclicFan h).rayGenerator_mem (planarCyclicFanRayEquiv h j)
      rw [rayGenerator_planarCyclicFanRayEquiv] at hm; exact hle hm
    exact h.notMem_cone_of_ne hnot.1 hnot.2 hmem
  · rintro (rfl | rfl) <;>
      rw [toCone_planarCyclicFanRayEquiv, planarCyclicMaxCone_def, PointedCone.hull,
        Submodule.span_le, Set.singleton_subset_iff]
    · exact fst_mem_planarTwoRayCone _ _
    · exact snd_mem_planarTwoRayCone _ _

private lemma fin3_distinct_sum {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) {a b c : Fin 3}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : f a + f b + f c = f 0 + f 1 + f 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (try exact absurd rfl hab) <;> (try exact absurd rfl hca) <;> (try exact absurd rfl hcb) <;>
    (dsimp only; ac_rfl)

/-- The standard projective plane fan `fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane` is a
projective toric fan. -/
theorem isProjectiveToricFan_stdProjPlane :
    IsProjectiveToricFan (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane) := by
  rw [fakeProjPlaneFan_def]
  let hstd := isFakeProjPlaneRays_stdProjPlane
  let hc := hstd.isCyclicPlanarFanRays; let Φ := planarCyclicFan hc
  let e := planarCyclicFanRayEquiv hc; let D : Φ.Ray →₀ ℤ := Finsupp.single (e 0) 1
  have hcn (k : Fin 3) : cyclicNext k = ![1, 2, 0] k := by
    fin_cases k <;> apply Fin.ext <;> simp [cyclicNext_val]
  have hD_apply (j : Fin 3) : -D (e j) = if j = 0 then -1 else 0 := by
    rcases eq_or_ne j 0 with rfl | hj <;> [simp [D]; simp [D, hj]]
  have hD_cartier : D ∈ Φ.divisorOfSupportFunction.range := by
    rw [mem_range_divisorOfSupportFunction_iff_maximal]
    intro σ hσ; obtain ⟨k, hk⟩ := (mem_planarCyclicFan_cones hc).mp hσ.prop
    rw [← hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan hc k) hk.le]
    let m₀ : (Fin 2 → ℤ) →+ ℤ :=
      { toFun := fun v ↦ -v 0, map_zero' := by simp, map_add' := fun _ _ ↦ by simp; ring }
    let m₂ : (Fin 2 → ℤ) →+ ℤ :=
      { toFun := fun v ↦ v 1 - v 0, map_zero' := by simp, map_add' := fun _ _ ↦ by simp; ring }
    let m : Fin 3 → (Fin 2 → ℤ) →+ ℤ := ![m₀, 0, m₂]
    refine ⟨m k, fun ρ hρ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective ρ
    rw [rayGenerator_planarCyclicFanRayEquiv, hD_apply]
    rcases (mem_planarCyclicMaxCone_ray_iff hc k j).mp hρ with hkj | hkj
    · rw [hkj]; fin_cases k <;> simp [m, m₀, m₂]
    · rw [hkj, hcn]; fin_cases k <;> simp [m, m₀, m₂]
  have hD_amp : IsAmpleCartierDivisor Φ D := by
    rw [isAmpleCartierDivisor_iff_forall_maximal_of_isComplete (isComplete_planarCyclicFan hc)
      hD_cartier]
    intro σ hσ m hm ρ hρ_not
    obtain ⟨k, hk⟩ := (mem_planarCyclicFan_cones hc).mp hσ.prop
    rw [← hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan hc k) hk.le] at hm hρ_not
    obtain ⟨j, rfl⟩ := e.surjective ρ
    let g : Fin 3 → ℤ := fun t ↦ m ((planarCyclicFan hc).rayGenerator (e t))
    let d : Fin 3 → ℤ := fun t ↦ D (e t)
    have hj_not : j ≠ k ∧ j ≠ ![1, 2, 0] k := by
      rw [← hcn, ← not_or, ← mem_planarCyclicMaxCone_ray_iff hc k j]; exact hρ_not
    have hg_sum : g 0 + g 1 + g 2 = 0 := by
      dsimp only [g]; rw [← map_add, ← map_add, rayGenerator_planarCyclicFanRayEquiv,
        rayGenerator_planarCyclicFanRayEquiv, rayGenerator_planarCyclicFanRayEquiv]
      change m (![1, 0] + ![0, 1] + ![-1, -1]) = 0; rw [hstd.2.2.2.1, map_zero]
    have hd_sum : d 0 + d 1 + d 2 = 1 := by
      dsimp [d, D]; simp only [Finsupp.single_apply, e.injective.eq_iff]; decide
    have hg_k : g k = -d k := hm (e k) ((mem_planarCyclicMaxCone_ray_iff hc k k).mpr (Or.inl rfl))
    have hg_n : g (![1, 2, 0] k) = -d (![1, 2, 0] k) := by
      rw [← hcn]
      exact hm (e (cyclicNext k))
        ((mem_planarCyclicMaxCone_ray_iff hc k (cyclicNext k)).mpr (Or.inr rfl))
    have hk_ne : k ≠ ![1, 2, 0] k := by fin_cases k <;> decide
    have h1 := (fin3_distinct_sum g hk_ne hj_not.1 hj_not.2).trans hg_sum
    have h2 := (fin3_distinct_sum d hk_ne hj_not.1 hj_not.2).trans hd_sum
    change -d j < g j; omega
  rw [isAmpleCartierDivisor_def] at hD_amp; obtain ⟨ψ, -, hψ_sc⟩ := hD_amp
  exact (isProjectiveToricFan_iff Φ).mpr ⟨isComplete_planarCyclicFan hc, Φ.toToricPicardGroup ψ,
    (isAmplePicardClass_toToricPicardGroup Φ ψ).mpr hψ_sc⟩

/-- The singular fake projective plane fan `chengSingularProjPlaneFan`
(`(2, 3), (1, -1), (-3, -2)`) is a projective toric fan. -/
theorem isProjectiveToricFan_chengSingularProjPlaneFan :
    IsProjectiveToricFan chengSingularProjPlaneFan :=
  (isAmplyEquivalentVia_stdProjPlane_chengSingularProjPlane.isProjectiveToricFan_iff
    (isComplete_fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane)
    isComplete_chengSingularProjPlaneFan).mp isProjectiveToricFan_stdProjPlane

/-- Joint non-vacuity witness instantiating `theorem_C`, `closure_strata_primitive_collection`,
and `toric_strata_intersection` on the amply equivalent projective toric pair
`(ℙ², chengSingularProjPlaneFan)` with a genuine rational ample class. -/
theorem witness_vsit_adjunction_stdProjPlane_chengSingular :
    let Φ₁ := fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane; let Φ₂ := chengSingularProjPlaneFan
    let hproj₁ := isProjectiveToricFan_stdProjPlane
    let hproj₂ := isProjectiveToricFan_chengSingularProjPlaneFan
    let hΨ := isAmplyEquivalentVia_stdProjPlane_chengSingularProjPlane
    ∃ (D : PicardRat Φ₂) (hD : D ∈ ampleConeRat Φ₂) (C : Finset Φ₂.Ray)
      (hC : Φ₂.IsPrimitiveCollection C),
      @Stratification.Equivalent (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray) _ _
        (@Stratification.mapHomeomorph _ _ (affineZariskiTopology ℂ Φ₁.Ray)
          (affineZariskiTopology ℂ Φ₂.Ray) _ (rayCoordZariskiHomeomorph chengProjPlaneRayEquiv)
          (rAmpleHesselinkStratificationRat Φ₁ hproj₁
            (amplyEquivPicardRatIso hproj₁.isComplete hproj₂.isComplete hΨ D)
            ((amplyEquivPicardRatIso_mem_ampleConeRat_iff hproj₁.isComplete hproj₂.isComplete hΨ
              D).mpr hD)))
        (rAmpleHesselinkStratificationRat Φ₂ hproj₂ D hD) ∧
      @closure (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray)
        (rAmpleStratum Φ₂ hproj₂ (picardRatToReal Φ₂ D) (mem_ampleConeRat_iff.mp hD)
          (rAmplePrimCollectionWorstCochar Φ₂ hproj₂ (picardRatToReal Φ₂ D)
            (mem_ampleConeRat_iff.mp hD) hC)) =
        primitiveCollectionLocus Φ₂ C ∧
      {(0 : Φ₂.Ray → ℂ)} =
        ⋂ v ∈ rAmpleFinset Φ₂ hproj₂ (picardRatToReal Φ₂ D) (mem_ampleConeRat_iff.mp hD),
          @closure (Φ₂.Ray → ℂ) (affineZariskiTopology ℂ Φ₂.Ray)
            (rAmpleStratum Φ₂ hproj₂ (picardRatToReal Φ₂ D) (mem_ampleConeRat_iff.mp hD) v) := by
  let Φ₁ := fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane; let Φ₂ := chengSingularProjPlaneFan
  let hproj₁ := isProjectiveToricFan_stdProjPlane
  let hproj₂ := isProjectiveToricFan_chengSingularProjPlaneFan
  let hΨ := isAmplyEquivalentVia_stdProjPlane_chengSingularProjPlane
  obtain ⟨p₂, hp₂⟩ := hproj₂.exists_ample; let D : PicardRat Φ₂ := (1 : ℚ) ⊗ₜ[ℤ] p₂
  have hD : D ∈ ampleConeRat Φ₂ := by
    rw [mem_ampleConeRat_iff, picardRatToReal_tmul, Rat.cast_one, one_smul]
    exact (isAmplePicardClass_iff_mem_ampleCone hproj₂ p₂).mp hp₂
  let _ := instFintypeFanRay Φ₂
  have hC : Φ₂.IsPrimitiveCollection (Finset.univ : Finset Φ₂.Ray) :=
    (isPrimitiveCollection_fakeProjPlaneFan_iff isFakeProjPlaneRays_chengSingularProjPlane _).mpr
      fun ρ ↦ Finset.mem_univ ρ
  obtain ⟨-, -, -, -, hC_eq⟩ := (theorem_C hproj₁ hproj₂ hΨ).1 D hD
  exact ⟨D, hD, Finset.univ, hC, hC_eq,
    closure_rAmpleStratum_primCollectionWorstCochar hproj₂ (mem_ampleConeRat_iff.mp hD) hC,
    (toric_strata_intersection hproj₂ (mem_ampleConeRat_iff.mp hD)).1⟩

end NonVacuityWitness

end Papers.arxiv_2102_02686
