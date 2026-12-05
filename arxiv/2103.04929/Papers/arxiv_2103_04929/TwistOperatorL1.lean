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

public import Papers.arxiv_2103_04929.CovariantRealization

import Mathlib.Topology.UrysohnsLemma

/-!
# Contractive Surjection `T_ξ : L¹(G) → L¹_ξ(G, N)` (`arXiv:2103.04929`, Section 4, Part 2c)

This module constructs and characterizes the unique contractive surjective linear extension
`twistOperatorL1 : L¹(G) →L[ℂ] L¹_ξ(G, N)` of `T_ξ : C_c(G, ℂ) → 𝒞_ξ(G, N)`, proving exact
`L¹`-norm-preserving lifting from `𝒞_ξ(G, N)`, surjectivity onto `L¹_ξ(G, N)`, and its locally
almost everywhere coset integral formula (`main.tex` lines 394–403) of Arash Ghaani Farashahi,
*"Banach Convolution Modules of Group Algebras on Covariant Functions of Characters of Normal
Subgroups"* (`arXiv:2103.04929v1`), under standard Lean axioms.

## Main declarations

- `norm_twistOperator_one_le`, `exists_lift_twistOperator_norm_eq`: `L¹` contraction bound and
  norm-preserving `C_c(G, ℂ)` lift for `T_ξ`.
- `twistOperatorL1`, `twistOperatorL1_ccToLp`, `opNorm_twistOperatorL1_le`,
  `norm_twistOperatorL1_le`, `twistOperatorL1_unique`: unique continuous linear extension
  `L¹(G) →L[ℂ] L¹_ξ(G, N)`.
- `twistOperatorL1_surjective`, `locallyAE_twistOperatorL1_eq`: surjectivity onto `L¹_ξ(G, N)` and
  locally almost everywhere coset integral formula.

## Source correspondence

- `main.tex` (`arXiv:2103.04929v1`, Section 4, lines 394–403):
  `norm_twistOperator_one_le`, `exists_lift_twistOperator_norm_eq`, `twistOperatorL1`,
  `twistOperatorL1_surjective`, `locallyAE_twistOperatorL1_eq`.

## Formalization Notes

None.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

section Helpers

private lemma t2Space_quotient_of_isClosed_twist {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

private lemma ker_le_of_norm_le' {E₀ E F : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f₀ : E₀ →ₗ[ℂ] F} {i : E₀ →ₗ[ℂ] E} {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) :
    LinearMap.ker i ≤ LinearMap.ker f₀ := fun x hx ↦
  norm_le_zero_iff.mp <| (hf₀ x).trans (by rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero])

private noncomputable def denseRangeCLM' {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) {C : ℝ}
    (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) : LinearMap.range i →L[ℂ] F :=
  (((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le' hf₀)).comp
    i.quotKerEquivRange.symm.toLinearMap).mkContinuous C fun ⟨y, x, hxy⟩ ↦ by
      have hval : ((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le' hf₀))
          (i.quotKerEquivRange.symm ⟨y, x, hxy⟩) = f₀ x := by
        have hq : i.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨y, x, hxy⟩ := Subtype.ext hxy
        rw [← hq, LinearEquiv.symm_apply_apply]; rfl
      simpa [LinearMap.comp_apply, hval, ← hxy] using hf₀ x

private lemma denseRangeCLM'_apply {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) {C : ℝ}
    (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) (x : E₀) :
    denseRangeCLM' f₀ i hf₀ ⟨i x, x, rfl⟩ = f₀ x := by
  change ((LinearMap.ker i).liftQ f₀ (ker_le_of_norm_le' hf₀))
    (i.quotKerEquivRange.symm ⟨i x, x, rfl⟩) = f₀ x
  have hq : i.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨i x, x, rfl⟩ := Subtype.ext rfl
  rw [← hq, LinearEquiv.symm_apply_apply]; rfl

private lemma denseRange_subtypeL' {E₀ E : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {i : E₀ →ₗ[ℂ] E} (hd : DenseRange i) :
    DenseRange (LinearMap.range i).subtypeL := by
  have hr : Set.range (LinearMap.range i).subtypeL = Set.range i := by ext y; simp
  rw [DenseRange, hr]; exact hd

private noncomputable def extendDenseOfNorm' {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) : E →L[ℂ] F :=
  let g₀ : LinearMap.range i →L[ℂ] F := denseRangeCLM' f₀ i hf₀
  let e : LinearMap.range i →L[ℂ] E := (LinearMap.range i).subtypeL
  let he_ui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let he_dense : DenseRange e := denseRange_subtypeL' hd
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

private lemma extendDenseOfNorm'_eq {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) (x : E₀) :
    extendDenseOfNorm' f₀ i hd hf₀ (i x) = f₀ x := by
  let g₀ : LinearMap.range i →L[ℂ] F := denseRangeCLM' f₀ i hf₀
  let e : LinearMap.range i →L[ℂ] E := (LinearMap.range i).subtypeL
  let he_ui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  let he_dense : DenseRange e := denseRange_subtypeL' hd
  have h_eq := uniformly_extend_of_ind he_ui he_dense g₀.uniformContinuous ⟨i x, x, rfl⟩
  change (he_ui.isDenseInducing he_dense).extend g₀ (e ⟨i x, x, rfl⟩) = f₀ x
  rw [h_eq]; exact denseRangeCLM'_apply f₀ i hf₀ x

private lemma opNorm_extendDenseOfNorm'_le {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hC : 0 ≤ C) (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖) :
    ‖extendDenseOfNorm' f₀ i hd hf₀‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ hd.induction ?_
    (isClosed_le (continuous_norm.comp (extendDenseOfNorm' f₀ i hd hf₀).continuous)
      (continuous_const.mul continuous_norm)) v
  rintro _ ⟨x, rfl⟩; rw [extendDenseOfNorm'_eq]; exact hf₀ x

private lemma extendDenseOfNorm'_unique {E₀ E F : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f₀ : E₀ →ₗ[ℂ] F) (i : E₀ →ₗ[ℂ] E) (hd : DenseRange i)
    {C : ℝ} (hf₀ : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖i x‖)
    (T : E →L[ℂ] F) (hT : ∀ x : E₀, T (i x) = f₀ x) :
    T = extendDenseOfNorm' f₀ i hd hf₀ := by
  refine ContinuousLinearMap.ext fun v ↦ hd.induction ?_
    (isClosed_eq T.continuous (extendDenseOfNorm' f₀ i hd hf₀).continuous) v
  rintro _ ⟨x, rfl⟩; rw [hT x, extendDenseOfNorm'_eq]

end Helpers

/-! ### Contractive surjection `T_ξ : L^1(G) →L[ℂ] L^1_ξ(G, N)` -/

section TwistOperatorL1

private lemma norm_mul_conj_char {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
    (ξ : PontryaginDual N) (z : ℂ) (s : N) : ‖z * starRingEnd ℂ (ξ s : ℂ)‖ = ‖z‖ := by
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe (ξ s), mul_one]

private lemma char_mul_conj {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
    (ξ : PontryaginDual N) (s : N) : (ξ s : ℂ) * starRingEnd ℂ (ξ s : ℂ) = 1 := by
  rw [RCLike.mul_conj, Circle.norm_coe (ξ s)]; norm_num

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

/-- Contraction bound `‖T_ξ(f)‖_{(1)} ≤ ‖f‖_{L^1(G)}` for `f ∈ C_c(G, ℂ)`. -/
theorem norm_twistOperator_one_le (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N)
    (f : C_c(G, ℂ)) :
    covariantLpNorm hN μG μN 1 (twistOperator hN μN ξ f) ≤ ‖ccToLp 1 μG f‖ := by
  have hfn_c : Continuous (fun g : G ↦ ‖(f : G → ℂ) g‖) := f.continuous.norm
  have hfn_s : HasCompactSupport (fun g : G ↦ ‖(f : G → ℂ) g‖) := f.hasCompactSupport.norm
  rw [covariantLpNorm_of_pos hN μG μN zero_lt_one, div_one, Real.rpow_one, norm_ccToLp_one,
    ← integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN hfn_c hfn_s]
  refine integral_mono
    ((covariantAbsPow hN 1 zero_lt_one
      (twistOperator hN μN ξ f)).continuous.integrable_of_hasCompactSupport
      (covariantAbsPow hN 1 zero_lt_one (twistOperator hN μN ξ f)).hasCompactSupport)
    ((continuous_normalQuotientIntegral_of_hasCompactSupport hN μN hfn_c
      hfn_s).integrable_of_hasCompactSupport
      (hasCompactSupport_normalQuotientIntegral hN μN hfn_s)) fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [covariantAbsPow_mk, Real.rpow_one, twistOperator_apply, normalQuotientIntegral_mk]
    exact (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (Eventually.of_forall fun s ↦ norm_mul_conj_char ξ (f (x * (s : G))) s)

/-- Every `ψ ∈ 𝒞_ξ(G, N)` admits a compactly supported lift `f ∈ C_c(G, ℂ)` satisfying both
`T_ξ(f) = ψ` and the exact norm equality `‖f‖_{L^1(G)} = ‖ψ‖_{(1)}`. -/
theorem exists_lift_twistOperator_norm_eq (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N)
    (ψ : CovariantSpace G N ξ) :
    ∃ f : C_c(G, ℂ), twistOperator hN μN ξ f = ψ ∧
      ‖ccToLp 1 μG f‖ = covariantLpNorm hN μG μN 1 ψ := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed_twist hN
  let K : Set (G ⧸ N) := (QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ
  have hKc : IsCompact K :=
    isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport' ψ.norm_mul_subgroup
  obtain ⟨χ₀, hχ_one, -, hχ_supp, hχ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hKc isClosed_empty (disjoint_empty K)
  let χ : C_c(G ⧸ N, ℝ) := ⟨χ₀, hχ_supp⟩
  obtain ⟨η, hη_int, hη_nn⟩ := exists_lift_normalQuotientIntegral_eq hN μN χ
  have hη0 : ∀ g : G, 0 ≤ η g := hη_nn fun q ↦ (hχ_Icc q).1
  let f : C_c(G, ℂ) :=
    ⟨⟨fun g ↦ (η g : ℂ) * ψ g, (Complex.continuous_ofReal.comp η.continuous).mul ψ.continuous⟩,
      HasCompactSupport.intro' η.hasCompactSupport (isClosed_tsupport η) fun g hg ↦ by
        simp [image_eq_zero_of_notMem_tsupport hg]⟩
  refine ⟨f, ?_, ?_⟩
  · ext x; rw [twistOperator_apply]
    have hpt : ∀ s : N, (f : G → ℂ) (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) =
        (η (x * (s : G)) : ℂ) * ψ x := fun s ↦ by
      change ((η (x * (s : G)) : ℂ) * ψ (x * (s : G))) * starRingEnd ℂ (ξ s : ℂ) = _
      rw [ψ.isCovariant x s]
      calc
        ((η (x * (s : G)) : ℂ) * ((ξ s : ℂ) * ψ x)) * starRingEnd ℂ (ξ s : ℂ)
            = (η (x * (s : G)) : ℂ) * ((ξ s : ℂ) * starRingEnd ℂ (ξ s : ℂ)) * ψ x := by ring
        _ = (η (x * (s : G)) : ℂ) * ψ x := by rw [char_mul_conj ξ s, mul_one]
    have hint_ofReal : ∫ s : N, (η (x * (s : G)) : ℂ) ∂μN =
        ↑(∫ s : N, η (x * (s : G)) ∂μN) := by
      simp_rw [← RCLike.ofReal_eq_complex_ofReal]; exact integral_ofReal
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_mul_const, hint_ofReal,
      ← normalQuotientIntegral_mk μN (⇑η) x, hη_int]
    by_cases hx : x ∈ tsupport ψ
    · rw [show χ (x : G ⧸ N) = 1 from hχ_one ⟨x, hx, rfl⟩, Complex.ofReal_one, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · have hfn_c : Continuous (fun g : G ↦ ‖(f : G → ℂ) g‖) := f.continuous.norm
    have hfn_s : HasCompactSupport (fun g : G ↦ ‖(f : G → ℂ) g‖) := f.hasCompactSupport.norm
    rw [norm_ccToLp_one, covariantLpNorm_of_pos hN μG μN zero_lt_one, div_one, Real.rpow_one,
      ← integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN hfn_c hfn_s]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [normalQuotientIntegral_mk, covariantAbsPow_mk, Real.rpow_one]
      have hpt : ∀ s : N, ‖(f : G → ℂ) (x * (s : G))‖ = η (x * (s : G)) * ‖ψ x‖ := fun s ↦ by
        change ‖(η (x * (s : G)) : ℂ) * ψ (x * (s : G))‖ = _
        rw [norm_mul, Complex.norm_of_nonneg (hη0 _), ψ.norm_mul_subgroup x s]
      simp_rw [hpt, integral_mul_const, ← normalQuotientIntegral_mk μN (⇑η) x, hη_int]
      by_cases hx : x ∈ tsupport ψ
      · rw [show χ (x : G ⧸ N) = 1 from hχ_one ⟨x, hx, rfl⟩, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Unique continuous linear contraction `T_ξ : L^1(G) →L[ℂ] L^1_ξ(G, N)` extending
`twistOperator hN μN ξ` from `C_c(G, ℂ)`. -/
noncomputable def twistOperatorL1 (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) :
    Lp ℂ 1 μG →L[ℂ] CovariantLp hN μG μN ξ 1 :=
  extendDenseOfNorm' ((ofCovariantSpace hN μG μN ξ 1).comp (twistOperator hN μN ξ))
    (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG) fun g ↦ by
      rw [one_mul, LinearMap.comp_apply, norm_ofCovariantSpace]
      exact norm_twistOperator_one_le hN μG μN ξ g

/-- Agreement of `twistOperatorL1` with `twistOperator` on `C_c(G, ℂ)`. -/
@[simp] theorem twistOperatorL1_ccToLp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (f : C_c(G, ℂ)) :
    twistOperatorL1 hN μG μN ξ (ccToLp 1 μG f) =
      ofCovariantSpace hN μG μN ξ 1 (twistOperator hN μN ξ f) :=
  extendDenseOfNorm'_eq _ (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG) _ f

/-- Operator norm bound `‖twistOperatorL1 hN μG μN ξ‖ ≤ 1`. -/
theorem opNorm_twistOperatorL1_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) :
    ‖twistOperatorL1 hN μG μN ξ‖ ≤ 1 :=
  opNorm_extendDenseOfNorm'_le _ (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG)
    zero_le_one _

/-- Contraction estimate `‖twistOperatorL1 hN μG μN ξ f‖ ≤ ‖f‖` for every `f ∈ L^1(G)`. -/
theorem norm_twistOperatorL1_le (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (f : Lp ℂ 1 μG) :
    ‖twistOperatorL1 hN μG μN ξ f‖ ≤ ‖f‖ := by
  simpa using (twistOperatorL1 hN μG μN ξ).le_of_opNorm_le (opNorm_twistOperatorL1_le hN μG μN ξ) f

/-- Uniqueness of `twistOperatorL1` among continuous linear maps `L^1(G) →L[ℂ] L^1_ξ(G, N)`
agreeing with `twistOperator` on `C_c(G, ℂ)`. -/
theorem twistOperatorL1_unique (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N)
    (T : Lp ℂ 1 μG →L[ℂ] CovariantLp hN μG μN ξ 1)
    (hT : ∀ f : C_c(G, ℂ),
      T (ccToLp 1 μG f) = ofCovariantSpace hN μG μN ξ 1 (twistOperator hN μN ξ f)) :
    T = twistOperatorL1 hN μG μN ξ :=
  extendDenseOfNorm'_unique _ (ccToLp 1 μG) (denseRange_ccToLp 1 ENNReal.one_ne_top μG) _ T hT

/-- Surjectivity of the extended contraction `twistOperatorL1 : L^1(G) →L[ℂ] L^1_ξ(G, N)`. -/
theorem twistOperatorL1_surjective (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) :
    Function.Surjective (twistOperatorL1 hN μG μN ξ) := by
  intro 𝔄
  let ψ := covariantLpRapidSeq hN μG μN ξ 1 𝔄
  let δ : ℕ → CovariantSpace G N ξ := fun k ↦ match k with | 0 => ψ 0 | n + 1 => ψ (n + 1) - ψ n
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ofCovariantSpace hN μG μN ξ 1 (δ k) =
      ofCovariantSpace hN μG μN ξ 1 (ψ n) := fun n ↦ by
    induction n with
    | zero => simp [δ]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← map_add]
      congr 1; change ψ m + (ψ (m + 1) - ψ m) = ψ (m + 1); abel
  have hsum_δ : Summable fun k ↦ covariantLpNorm hN μG μN 1 (δ k) :=
    (summable_nat_add_iff 1).mp (summable_covariantLpRapidSeq_step hN μG μN ξ 1 𝔄)
  choose g hg_eq hg_norm using fun k ↦ exists_lift_twistOperator_norm_eq hN μG μN ξ (δ k)
  have hsum_g : Summable fun k ↦ ccToLp 1 μG (g k) :=
    Summable.of_norm (by simp_rw [hg_norm]; exact hsum_δ)
  refine ⟨∑' k : ℕ, ccToLp 1 μG (g k), ?_⟩
  have hmap_sum := hsum_g.hasSum.map (twistOperatorL1 hN μG μN ξ)
    (twistOperatorL1 hN μG μN ξ).continuous
  simp_rw [Function.comp_def, twistOperatorL1_ccToLp, hg_eq] at hmap_sum
  have htarget : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ofCovariantSpace hN μG μN ξ 1 (δ k))
      atTop (𝓝 𝔄) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simp_rw [htele]
    exact tendsto_covariantLpRapidSeq hN μG μN ξ 1 𝔄
  exact tendsto_nhds_unique hmap_sum.tendsto_sum_nat htarget

/-- Locally almost everywhere coset integral formula for `T_ξ(f)` (`f ∈ L^1(G)`): for locally
`μG`-almost every `x ∈ G`, `s ↦ f (x * s) * conj (ξ s)` is `μN`-integrable and
`covariantLpToFun ... (twistOperatorL1 ... f) x = ∫ s : N, f (x * s) * conj (ξ s) ∂μN`. -/
theorem locallyAE_twistOperatorL1_eq (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (f : Lp ℂ 1 μG) :
    LocallyAE (fun x : G ↦
      Integrable (fun s : N ↦ f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)) μN ∧
        covariantLpToFun hN μG μN ξ 1 (twistOperatorL1 hN μG μN ξ f) x =
          ∫ s : N, f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN) μG := by
  let ν := normalQuotientHaar hN μG μN
  choose φ hφ_lt using fun n : ℕ ↦ exists_ccToLp_norm_sub_lt 1 ENNReal.one_ne_top μG f
    (show 0 < (2⁻¹ : ℝ) ^ (n + 2) by positivity)
  let ψ : ℕ → CovariantSpace G N ξ := fun n ↦ twistOperator hN μN ξ (φ n)
  have hψ_lt : ∀ n : ℕ, ‖ofCovariantSpace hN μG μN ξ 1 (ψ n) - twistOperatorL1 hN μG μN ξ f‖ <
      (2⁻¹ : ℝ) ^ (n + 2) := fun n ↦ by
    rw [← twistOperatorL1_ccToLp, ← map_sub]
    exact (norm_twistOperatorL1_le hN μG μN ξ _).trans_lt (hφ_lt n)
  have hψ_tend : Tendsto (fun n ↦ ofCovariantSpace hN μG μN ξ 1 (ψ n)) atTop
      (𝓝 (twistOperatorL1 hN μG μN ξ f)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hψ_lt n).le) <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).comp
        (tendsto_add_atTop_nat 2)
  have hψ_sum : Summable fun k ↦ covariantLpNorm hN μG μN 1 (ψ (k + 1) - ψ k) := by
    refine Summable.of_nonneg_of_le (f := fun k ↦ (2⁻¹ : ℝ) ^ (k + 1))
      (fun _ ↦ covariantLpNorm_nonneg hN μG μN 1 _) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right
        (2⁻¹ : ℝ)).congr fun _ ↦ by ring)
    rw [← norm_ofCovariantSpace hN μG μN ξ 1, map_sub]
    calc
      ‖ofCovariantSpace hN μG μN ξ 1 (ψ (k + 1)) - ofCovariantSpace hN μG μN ξ 1 (ψ k)‖
          = ‖(ofCovariantSpace hN μG μN ξ 1 (ψ (k + 1)) - twistOperatorL1 hN μG μN ξ f) -
              (ofCovariantSpace hN μG μN ξ 1 (ψ k) - twistOperatorL1 hN μG μN ξ f)‖ := by
            congr 1; abel
      _ ≤ (2⁻¹ : ℝ) ^ (k + 3) + (2⁻¹ : ℝ) ^ (k + 2) :=
            (norm_sub_le _ _).trans (add_le_add (hψ_lt (k + 1)).le (hψ_lt k).le)
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
            have hpos : 0 < (2⁻¹ : ℝ) ^ k := by positivity
            linarith [show (2⁻¹ : ℝ) ^ (k + 3) + (2⁻¹ : ℝ) ^ (k + 2) =
              (3 / 8 : ℝ) * (2⁻¹ : ℝ) ^ k by ring,
              show (2⁻¹ : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k by ring]
  have hf_int : Integrable (f : G → ℂ) μG := memLp_one_iff_integrable.mp (Lp.memLp f)
  let err : ℕ → G → ℝ := fun n g ↦ ‖(f : G → ℂ) g - φ n g‖
  have herr_int : ∀ n, Integrable (err n) μG := fun n ↦
    (hf_int.sub ((φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport)).norm
  have hqerr_int : ∀ n, Integrable (normalQuotientIntegral μN (err n)) ν := fun n ↦
    (herr_int n).integrable_normalQuotientIntegral hN μN
  have hqerr_bound : ∀ n, ∫⁻ q, ‖normalQuotientIntegral μN (err n) q‖ₑ ∂ν ≤
      (2⁻¹ : ℝ≥0∞) ^ (n + 2) := fun n ↦ by
    have hnn : ∀ q, 0 ≤ normalQuotientIntegral μN (err n) q :=
      normalQuotientIntegral_nonneg μN fun _ ↦ norm_nonneg _
    have hreal_le : ∫ q, normalQuotientIntegral μN (err n) q ∂ν ≤ (2⁻¹ : ℝ) ^ (n + 2) := by
      rw [(herr_int n).integral_normalQuotientIntegral_eq hN μN]
      have hnorm_eq : ∫ g, err n g ∂μG = ‖ccToLp 1 μG (φ n) - f‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        have hlint : ∫⁻ g, ‖(ccToLp 1 μG (φ n) - f : Lp ℂ 1 μG) g‖ₑ ∂μG =
            ∫⁻ g, ‖(f : G → ℂ) g - φ n g‖ₑ ∂μG := by
          refine lintegral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (ccToLp 1 μG (φ n)) f, coeFn_ccToLp 1 μG (φ n)] with g hs hc
          simp only [Pi.sub_apply] at hs; rw [hs, hc, eNorm_sub_rev]
        rw [hlint, ← integral_norm_eq_lintegral_eNorm (f := fun g ↦ (f : G → ℂ) g - φ n g)
          (hf_int.sub ((φ n).continuous.integrable_of_hasCompactSupport
            (φ n).hasCompactSupport)).aestronglyMeasurable]
      rw [hnorm_eq]; exact (hφ_lt n).le
    have hlint_eq : ∫⁻ q, ‖normalQuotientIntegral μN (err n) q‖ₑ ∂ν =
        ENNReal.ofReal (∫ q, normalQuotientIntegral μN (err n) q ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hqerr_int n) (Eventually.of_forall hnn)]
      exact lintegral_congr fun q ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hnn q)]
    rw [hlint_eq]
    have hlt := ENNReal.ofReal_le_ofReal hreal_le
    rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_ofNat] at hlt
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) < ∞ := by
    simp_rw [pow_add]; rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (ENNReal.tsum_geometric_two ▸ (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)).lt_top
  have hsum_qerr : ∫⁻ q, (∑' n, ‖normalQuotientIntegral μN (err n) q‖ₑ) ∂ν < ∞ := by
    rw [lintegral_tsum fun n ↦ (hqerr_int n).aestronglyMeasurable.eNorm]
    exact lt_of_le_of_lt (tsum_le_tsum hqerr_bound) hgeom
  have hae_qerr0 : ∀ᵐ q ∂ν, Tendsto (fun n ↦ normalQuotientIntegral μN (err n) q) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦
      (hqerr_int n).aestronglyMeasurable.eNorm) hsum_qerr.ne] with q hq
    have hen := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hq.ne
    have hnn : ∀ n, 0 ≤ normalQuotientIntegral μN (err n) q := fun n ↦
      normalQuotientIntegral_nonneg μN (fun _ ↦ norm_nonneg _) q
    have hreal : Tendsto (fun n ↦ ‖normalQuotientIntegral μN (err n) q‖) atTop (𝓝 0) := by
      simpa [Function.comp_def, toReal_eNorm] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen
    exact hreal.congr fun n ↦ Real.norm_of_nonneg (hnn n)
  have hae_quot : ∀ᵐ q ∂ν, ∀ x : G, (x : G ⧸ N) = q →
      Integrable (fun s : N ↦ f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)) μN ∧
        covariantLpToFun hN μG μN ξ 1 (twistOperatorL1 hN μG μN ξ f) x =
          ∫ s : N, f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN := by
    filter_upwards [ae_quotient_tendsto_of_summable_covariantLp hN μG μN ξ 1 hψ_tend hψ_sum,
      hf_int.ae_integrable_coset hN μN, hae_qerr0] with q hq_ψ hq_int hq_err x rfl
    let s₀ : N :=
      ⟨(Quotient.out (x : G ⧸ N))⁻¹ * x, by rw [← QuotientGroup.eq, QuotientGroup.out_eq']⟩
    have hf_x_int : Integrable (fun s : N ↦ (f : G → ℂ) (x * (s : G))) μN := by
      have hemb : MeasurableEmbedding (fun s : N ↦ s₀ * s) :=
        (Homeomorph.mulLeft s₀).toMeasurableEquiv.measurableEmbedding
      have hcomp := (hemb.integrable_map_iff (g := fun t : N ↦
        (f : G → ℂ) (Quotient.out (x : G ⧸ N) * (t : G)))).mp
        (by rwa [Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := μN) s₀])
      exact hcomp.congr (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def]; congr 1; simp [s₀, mul_assoc])
    have hchar_cont : Continuous (fun s : N ↦ starRingEnd ℂ (ξ s : ℂ)) :=
      Complex.continuous_conj.comp (continuous_subtype_val.comp ξ.continuous)
    have hf_tw_int : Integrable (fun s : N ↦ f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)) μN :=
      hf_x_int.norm.mono' (hf_x_int.aestronglyMeasurable.mul hchar_cont.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ (norm_mul_conj_char ξ ((f : G → ℂ) (x * (s : G))) s).le)
    have h_int_tend : Tendsto (fun n ↦ ψ n x) atTop
        (𝓝 (∫ s : N, (f : G → ℂ) (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hq_err
      have hφ_tw_int : Integrable (fun s : N ↦ φ n (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)) μN :=
        (((φ n).continuous.comp (continuous_const.mul continuous_subtype_val)).mul
          hchar_cont).integrable_of_hasCompactSupport
          ((hasCompactSupport_cosetRestrict hN (φ n).hasCompactSupport x).mul_right)
      change ‖twistOperator hN μN ξ (φ n) x -
        ∫ s : N, (f : G → ℂ) (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN‖ ≤ _
      rw [twistOperator_apply, ← integral_sub hφ_tw_int hf_tw_int, normalQuotientIntegral_mk]
      refine (norm_integral_le_integral_norm _).trans <|
        le_of_eq (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
      dsimp only [err]; rw [← sub_mul, norm_mul_conj_char ξ _ s, norm_sub_rev]
    exact ⟨hf_tw_int, tendsto_nhds_unique (hq_ψ x rfl) h_int_tend⟩
  exact (locallyAE_of_ae_quotient hN μG μN hae_quot).mono fun x hx ↦ hx x rfl

end TwistOperatorL1

end

end Papers.arxiv_2103_04929
