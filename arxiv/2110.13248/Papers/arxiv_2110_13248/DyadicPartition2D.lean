module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13248.ConcreteDomains
public import Papers.arxiv_2110_13248.MultiscaleCEM2

/-!
# Concrete 2D Dyadic Multiscale Partition and Non-Degenerate CEM Splitting

This module constructs a concrete 2×2 dyadic coarse partition `dyadicPartition2D` of
`unitSquare2D = (0, 1)²` (`H = 1 / 2`) paired with a high-contrast (`10⁶` vs `1`) channel
permeability field `highContrastChannelKappa` and two-dimensional local Galerkin spaces
`dyadicLocalSpace` (`arXiv:2110.13248v1`).

## Main declarations

- `dyadicSquare2D`, `dyadicPartition2D`: 2×2 open coarse mesh on `(0, 1)²` with oversampling
  domains `K_plus _ := unitSquare2D` and constant partition of unity.
- `instIsAlmostEverywherePartitionDyadicPartition2D`: a.e. coverage of `(0, 1)²` via Lebesgue
  measure zero of coordinate hyperplanes `x j = 1 / 2`.
- `instIsCoarseOversamplingDyadicPartition2D`: oversampling compatibility of `dyadicPartition2D`.
- `channelSquare2D`, `highContrastChannelKappa`, `highContrastAuxKappaTilde`: concrete `10⁶` vs
  `1` high-contrast permeability field and auxiliary weight `κ * H⁻²` (`H = 1 / 2`).
- `dyadicLocalBasisFun`, `dyadicLocalSpace`, `finrank_dyadicLocalSpace`: concrete 2D local spaces
  with `L^∞`-bounded smooth compactly supported basis functions.
- `one_le_dyadicKernelDim`, `dyadicVcem_ne_bot`, `dyadicVH2_ne_bot`: rank-nullity proof that
  `localGalerkinKernelSubspace` has dimension `≥ 1` on each coarse block and that both `V_cem`
  and `V_{H,2}` are nontrivial (`≠ ⊥`).

## Source correspondence

- Section 4 (`paper1.tex`, lines 550, 586–678): concrete 2D domain
  `Ω = [0, 1]²`, coarse partition `T_H`, high-contrast permeability `κ`, auxiliary weight
  `κ_tilde = κ H⁻²`, and nontrivial CEM multiscale subspaces `V_cem`, `V_{H,2}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Concrete 2×2 dyadic coarse partition of `unitSquare2D` -/

section DyadicMesh

/-- Open half-interval `(0, 1/2)` for `b = 0` and `(1/2, 1)` for `b = 1`. -/
def dyadicHalf (b : Fin 2) : Set ℝ :=
  if b = 0 then Ioo 0 (1 / 2) else Ioo (1 / 2) 1

lemma isOpen_dyadicHalf (b : Fin 2) : IsOpen (dyadicHalf b) := by
  fin_cases b <;> exact isOpen_Ioo

lemma dyadicHalf_subset_Ioo (b : Fin 2) : dyadicHalf b ⊆ Ioo (0 : ℝ) 1 := by
  fin_cases b <;> intro t ht
  · exact ⟨ht.1, by linarith [ht.2]⟩
  · exact ⟨by linarith [ht.1], ht.2⟩

lemma disjoint_dyadicHalf {b₁ b₂ : Fin 2} (hne : b₁ ≠ b₂) :
    Disjoint (dyadicHalf b₁) (dyadicHalf b₂) := by
  fin_cases b₁ <;> fin_cases b₂
  · exact (hne rfl).elim
  · rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have h₁ : t ∈ Ioo (0 : ℝ) (1 / 2) := by simpa [dyadicHalf] using ht₁
    have h₂ : t ∈ Ioo (1 / 2 : ℝ) 1 := by simpa [dyadicHalf] using ht₂
    linarith [h₁.2, h₂.1]
  · rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have h₁ : t ∈ Ioo (1 / 2 : ℝ) 1 := by simpa [dyadicHalf] using ht₁
    have h₂ : t ∈ Ioo (0 : ℝ) (1 / 2) := by simpa [dyadicHalf] using ht₂
    linarith [h₁.1, h₂.2]
  · exact (hne rfl).elim

lemma mem_dyadicHalf_of_ne {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hne : t ≠ 1 / 2) :
    ∃ b : Fin 2, t ∈ dyadicHalf b := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨0, by dsimp [dyadicHalf]; exact ⟨ht.1, hlt⟩⟩
  · exact ⟨1, by dsimp [dyadicHalf]; exact ⟨hgt, ht.2⟩⟩

/-- Open coarse dyadic subsquare indexed by `i : Fin 2 × Fin 2` inside `unitSquare2D`. -/
def dyadicSquare2D (i : Fin 2 × Fin 2) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ dyadicHalf i.1 ∧ x 1 ∈ dyadicHalf i.2},
    ((isOpen_dyadicHalf i.1).preimage (EuclideanSpace.proj 0).continuous).inter
      ((isOpen_dyadicHalf i.2).preimage (EuclideanSpace.proj 1).continuous)⟩

lemma mem_dyadicSquare2D {i : Fin 2 × Fin 2} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ dyadicSquare2D i ↔ x 0 ∈ dyadicHalf i.1 ∧ x 1 ∈ dyadicHalf i.2 :=
  Iff.rfl

lemma dyadicSquare2D_le (i : Fin 2 × Fin 2) : dyadicSquare2D i ≤ unitSquare2D := by
  intro x hx
  exact mem_unitSquare2D.mpr ⟨dyadicHalf_subset_Ioo i.1 hx.1, dyadicHalf_subset_Ioo i.2 hx.2⟩

lemma pairwise_disjoint_dyadicSquare2D :
    Pairwise (Disjoint on fun i : Fin 2 × Fin 2 ↦
      (dyadicSquare2D i : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  by_cases h0 : i.1 = j.1
  · have h1 : i.2 ≠ j.2 := fun h1 ↦ hij (Prod.ext h0 h1)
    exact (Set.disjoint_left.mp (disjoint_dyadicHalf h1)) hxi.2 hxj.2
  · exact (Set.disjoint_left.mp (disjoint_dyadicHalf h0)) hxi.1 hxj.1

private def dyadicPoint (i : Fin 2 × Fin 2) (t₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if i.1 = 0 then t₀ else t₀ + 1 / 2, if i.2 = 0 then 1 / 4 else 3 / 4]

private lemma dyadicPoint_mem (i : Fin 2 × Fin 2) {t₀ : ℝ}
    (ht0 : 0 < t₀) (ht1 : t₀ < 1 / 2) : dyadicPoint i t₀ ∈ dyadicSquare2D i := by
  rcases i with ⟨i₀, i₁⟩
  rw [mem_dyadicSquare2D]
  refine ⟨?_, ?_⟩
  · fin_cases i₀ <;> simp [dyadicPoint, dyadicHalf, ht0] <;> linarith
  · fin_cases i₁ <;> simp [dyadicPoint, dyadicHalf] <;> norm_num

private def dyadicPartition2D_chi :
    PartitionOfUnity (Fin 2 × Fin 2)
      (↥(unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) Set.univ where
  toFun _ := ⟨fun _ ↦ 1 / 4, continuous_const⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' _ _ := by norm_num
  sum_eq_one' _ _ := by
    rw [finsum_eq_sum_of_fintype]
    simp [Fintype.card_prod]
  sum_le_one' _ := by
    rw [finsum_eq_sum_of_fintype]
    simp [Fintype.card_prod]

/-- Concrete 2×2 dyadic coarse multiscale partition of `unitSquare2D = (0, 1)²` with
oversampling domains `K_plus _ = unitSquare2D` and constant partition of unity `1 / 4`. -/
def dyadicPartition2D : CoarseMultiscalePartition unitSquare2D (Fin 2 × Fin 2) where
  K := dyadicSquare2D
  K_le := dyadicSquare2D_le
  pairwise_disjoint := pairwise_disjoint_dyadicSquare2D
  nonempty_K i := ⟨dyadicPoint i (1 / 4), dyadicPoint_mem i (by norm_num) (by norm_num)⟩
  K_plus _ := unitSquare2D
  K_le_K_plus := dyadicSquare2D_le
  K_plus_le _ := le_rfl
  χ := dyadicPartition2D_chi
  isSubordinate_χ _ x _ := x.2

@[simp, grind =]
theorem dyadicPartition2D_K (i : Fin 2 × Fin 2) :
    dyadicPartition2D.K i = dyadicSquare2D i := by
  unfold dyadicPartition2D
  rfl

@[simp, grind =]
theorem dyadicPartition2D_K_plus (i : Fin 2 × Fin 2) :
    dyadicPartition2D.K_plus i = unitSquare2D := by
  unfold dyadicPartition2D
  rfl

private lemma volume_coord_eq_half_zero (j : Fin 2) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x j = 1 / 2} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj j).toLinearMap
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun k ↦ if k = j then (1 : ℝ) else 0)
  have he_notMem : e ∉ S := by
    intro hmem
    have h0 : (EuclideanSpace.proj j) e = 0 := hmem
    change e j = 0 at h0
    have hej : e j = 1 := by simp [e]
    exact one_ne_zero (hej.symm.trans h0)
  have hne_top : S ≠ ⊤ := fun htop ↦ he_notMem (htop ▸ Submodule.mem_top)
  have hS0 : volume (S : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    Measure.addHaar_submodule volume S hne_top
  let shift : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun k ↦ if k = j then (-1 / 2 : ℝ) else 0)
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x j = 1 / 2} =
      (fun x ↦ x + shift) ⁻¹' (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    change x j = 1 / 2 ↔ (x + shift) j = 0
    have hsum : (x + shift) j = x j + (-1 / 2 : ℝ) := by simp [shift]
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [hpre, MeasureTheory.measure_preimage_add_right, hS0]

/-- `dyadicPartition2D` covers `unitSquare2D` almost everywhere with respect to Lebesgue measure.
-/
instance instIsAlmostEverywherePartitionDyadicPartition2D :
    IsAlmostEverywherePartition dyadicPartition2D where
  ae_mem_iUnion_K := by
    have hnull0 :
        ∀ᵐ x ∂volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))), x 0 ≠ 1 / 2 :=
      ae_restrict_of_ae (ae_iff.mpr <| by simpa using volume_coord_eq_half_zero 0)
    have hnull1 :
        ∀ᵐ x ∂volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))), x 1 ≠ 1 / 2 :=
      ae_restrict_of_ae (ae_iff.mpr <| by simpa using volume_coord_eq_half_zero 1)
    have hmemΩ :
        ∀ᵐ x ∂volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))),
          x ∈ (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) :=
      ae_restrict_mem unitSquare2D.isOpen.measurableSet
    filter_upwards [hmemΩ, hnull0, hnull1] with x hxΩ hx0 hx1
    obtain ⟨hx0_ioo, hx1_ioo⟩ := mem_unitSquare2D.mp hxΩ
    obtain ⟨b₀, hb₀⟩ := mem_dyadicHalf_of_ne hx0_ioo hx0
    obtain ⟨b₁, hb₁⟩ := mem_dyadicHalf_of_ne hx1_ioo hx1
    refine Set.mem_iUnion.mpr ⟨(b₀, b₁), ?_⟩
    rw [SetLike.mem_coe, dyadicPartition2D_K, mem_dyadicSquare2D]
    exact ⟨hb₀, hb₁⟩

/-- `dyadicPartition2D` satisfies coarse oversampling compatibility. -/
instance instIsCoarseOversamplingDyadicPartition2D : IsCoarseOversampling dyadicPartition2D where
  le_or_disjoint _ m :=
    Or.inl ((dyadicPartition2D.K_le m).trans_eq (dyadicPartition2D_K_plus _).symm)

end DyadicMesh

/-! ### 2. Concrete high-contrast channel permeability (`10⁶` vs `1`) -/

section HighContrastPermeability

/-- Interior high-contrast square channel `[1/4, 3/4]²` inside `(0, 1)²`. -/
def channelSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ x 1 ∈ Icc (1 / 4 : ℝ) (3 / 4)}

lemma measurableSet_channelSquare2D : MeasurableSet channelSquare2D :=
  (measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)

/-- Concrete high-contrast permeability taking value `10⁶` inside `channelSquare2D` and `1`
outside. -/
def highContrastChannelKappa : EuclideanSpace ℝ (Fin 2) → ℝ :=
  channelPermeability channelSquare2D (10 ^ 6) 1

theorem isPermeabilityField_highContrastChannelKappa :
    IsPermeabilityField unitSquare2D highContrastChannelKappa 1 (10 ^ 6) :=
  isPermeabilityField_channelPermeability unitSquare2D measurableSet_channelSquare2D
    zero_lt_one (by norm_num)

instance instIsUniformlyEllipticOnHighContrastChannelKappa :
    IsUniformlyEllipticOn unitSquare2D highContrastChannelKappa :=
  isPermeabilityField_highContrastChannelKappa.isUniformlyEllipticOn

/-- Auxiliary weight `κ_tilde = κ * H⁻²` on `unitSquare2D` for coarse mesh size `H = 1 / 2`. -/
def highContrastAuxKappaTilde : EuclideanSpace ℝ (Fin 2) → ℝ :=
  localAuxWeight highContrastChannelKappa (1 / 2)

instance instIsUniformlyEllipticOnHighContrastAuxKappaTilde :
    IsUniformlyEllipticOn unitSquare2D highContrastAuxKappaTilde :=
  isUniformlyEllipticOn_localAuxWeight unitSquare2D highContrastChannelKappa (by norm_num)

end HighContrastPermeability

/-! ### 3. Abstract non-degeneracy lemmas for `H¹₀(S)`, `V_{aux,2}`, `V_cem`, `V_{H,2}` -/

section AbstractNonDegeneracy

private theorem exists_two_disjoint_bumps_on {d : ℕ}
    {S : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain S] [IsUniformlyEllipticOn S κ]
    {p₁ p₂ : EuclideanSpace ℝ (Fin (d + 1))}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂) :
    ∃ u₀ u₁ : WeightedH10 S κ,
      weightedValueL S κ u₀ ≠ 0 ∧
      weightedValueL S κ u₁ ≠ 0 ∧
      ⟪weightedValueL S κ u₀, weightedValueL S κ u₁⟫_ℝ = 0 ∧
      (∀ᵐ x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        |(weightedValueL S κ u₀ : _ → ℝ) x| ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        |(weightedValueL S κ u₁ : _ → ℝ) x| ≤ 1) := by
  obtain ⟨w₀, w₁, φ₀, φ₁, _, _, hw₀, hw₁, _, _, _, _, _, hIcc, _, _, hae₀, hae₁, horth⟩ :=
    exists_disjoint_support_w1p0_of_exists_ne hp₁ hp₂ hne
  let u₀ : WeightedH10 S κ := WeightedH10.ofW1p0 w₀
  let u₁ : WeightedH10 S κ := WeightedH10.ofW1p0 w₁
  have hval₀ : weightedValueL S κ u₀ = TauCeti.W1p0.valueL w₀ :=
    (weightedValueL_apply S κ u₀).trans (TauCeti.W1p0.valueL_apply w₀).symm
  have hval₁ : weightedValueL S κ u₁ = TauCeti.W1p0.valueL w₁ :=
    (weightedValueL_apply S κ u₁).trans (TauCeti.W1p0.valueL_apply w₁).symm
  refine ⟨u₀, u₁, ?_, ?_, (congrArg₂ (inner ℝ) hval₀ hval₁).trans horth, ?_, ?_⟩
  · exact hval₀ ▸ hw₀
  · exact hval₁ ▸ hw₁
  · filter_upwards [hae₀] with x hx
    have hev := (hIcc x).1
    have hcoe : (weightedValueL S κ u₀ : _ → ℝ) x = (TauCeti.W1p.value w₀.1 : _ → ℝ) x :=
      congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ) x) (weightedValueL_apply S κ u₀)
    rw [hcoe, hx, abs_of_nonneg hev.1]
    exact hev.2
  · filter_upwards [hae₁] with x hx
    have hev := (hIcc x).2
    have hcoe : (weightedValueL S κ u₁ : _ → ℝ) x = (TauCeti.W1p.value w₁.1 : _ → ℝ) x :=
      congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ) x) (weightedValueL_apply S κ u₁)
    rw [hcoe, hx, abs_of_nonneg hev.1]
    exact hev.2

private theorem one_le_finrank_localGalerkinKernelSubspace_of_two
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx)
    (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
    [IsAlmostEverywherePartition P]
    (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
    [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
    {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
    (hntwo : ∀ i : ι_idx, n i = 2)
    (i : ι_idx) :
    1 ≤ Module.finrank ℝ
      (localGalerkinKernelSubspace P κ κ_tilde V_h hn (fun _ ↦ 1) i) := by
  let L₁ : ι_idx → ℕ := fun _ ↦ 1
  have hn_pos : 0 < n i := by rw [hntwo i]; norm_num
  let b := galerkinLocalEigenbasis (P.K i) κ κ_tilde (V_h i) (hn i)
  let ψ_i0 : WeightedH10 (P.K i) κ := (b ⟨0, hn_pos⟩ : WeightedH10 (P.K i) κ)
  let φ : V_h i →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        globalAuxForm P κ_tilde
          (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ v.1))
          (weightedValueL Ω κ (embedLocalToGlobal (P.K_subset i) κ ψ_i0))
      map_add' := fun u v ↦ by
        simp only [Submodule.coe_add, map_add, add_apply]
      map_smul' := fun r u ↦ by
        simp only [SetLike.val_smul, map_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  have hker_le : (LinearMap.ker φ).map (V_h i).subtype ≤
      localGalerkinKernelSubspace P κ κ_tilde V_h hn L₁ i := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_localGalerkinKernelSubspace_iff]
    refine ⟨v.2, ?_⟩
    rw [mem_localKernelSubspace_iff, mem_kernelSpaceVtilde_iff]
    refine (eq_auxProjectorLp_of_globalAuxForm_eq P κ κ_tilde V_h hn L₁ _
      (globalAuxSubspace P κ κ_tilde V_h hn L₁).zero_mem fun w hw ↦ ?_).trans
      (map_zero _)
    rw [map_zero, map_zero, zero_apply]
    rw [globalAuxSubspace_eq_span_auxBasis P κ κ_tilde V_h hn L₁] at hw
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp only [map_zero])
      (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by simp only [map_smul, smul_eq_mul, hx, mul_zero]) hw
    rcases hy with ⟨⟨m, j⟩, rfl⟩
    dsimp only
    rcases eq_or_ne m i with rfl | hne
    · have hj0 : j.1 = ⟨0, hn_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
      rw [hj0]
      exact hv
    · exact globalAuxForm_value_embedLocalToGlobal_eq_zero_of_disjoint P
        (P.K_subset i) (P.K_subset m) (P.pairwise_disjoint hne.symm) κ κ_tilde v.1 _
  have hrank : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ (LinearMap.ker φ) =
      Module.finrank ℝ (V_h i) :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℝ
  have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker φ) := by
    rw [hn i, hntwo i] at hrank
    omega
  have hmap_eq : Module.finrank ℝ ((LinearMap.ker φ).map (V_h i).subtype) =
      Module.finrank ℝ (LinearMap.ker φ) :=
    Submodule.finrank_map_subtype_eq (V_h i) (LinearMap.ker φ)
  exact hker_ge.trans (hmap_eq ▸ Submodule.finrank_mono hker_le)

private theorem cemSubspaceVcem_ne_bot_of_pos
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx)
    (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
    [IsAlmostEverywherePartition P] [IsCoarseOversampling P]
    (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
    [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
    {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
    (L : ι_idx → ℕ) (i₀ : ι_idx) (hLi₀ : 0 < L i₀) (hni₀ : 0 < n i₀) :
    cemSubspaceVcem P κ κ_tilde V_h hn L ≠ ⊥ := by
  let k₀ : Fin (n i₀) := ⟨0, hni₀⟩
  let φ₀ := cemLocalBasisFun P κ κ_tilde V_h hn L i₀ k₀
  have hmem : φ₀ ∈ cemSubspaceVcem P κ κ_tilde V_h hn L :=
    cemLocalBasisFun_mem_cemSubspaceVcem P κ κ_tilde V_h hn L i₀ k₀ hLi₀
  have hne : φ₀ ≠ 0 := by
    intro h0
    have hproj := auxProjectorLp_cemLocalBasisFun_eq P κ κ_tilde V_h hn L i₀ k₀ hLi₀
    have hzero : auxProjectorLp P κ κ_tilde V_h hn L (weightedValueL Ω κ φ₀) = 0 := by
      rw [h0, map_zero, map_zero]
    have heq0 := hzero.symm.trans hproj
    have hemb0 : embedLocalToGlobal (P.K_subset i₀) κ
        (galerkinLocalEigenbasis (P.K i₀) κ κ_tilde (V_h i₀) (hn i₀) k₀ :
          WeightedH10 (P.K i₀) κ) = 0 :=
      weightedValueL_injective Ω κ (heq0.symm.trans (map_zero _).symm)
    have hbas0 : (galerkinLocalEigenbasis (P.K i₀) κ κ_tilde (V_h i₀) (hn i₀) k₀ :
        WeightedH10 (P.K i₀) κ) = 0 :=
      embedLocalToGlobal_injective (P.K_subset i₀) κ (hemb0.trans (map_zero _).symm)
    have hnorm : ‖galerkinLocalEigenbasis (P.K i₀) κ κ_tilde (V_h i₀) (hn i₀) k₀‖ = 1 :=
      (galerkinLocalEigenbasis (P.K i₀) κ κ_tilde (V_h i₀) (hn i₀)).orthonormal.1 k₀
    have hnorm0 : ‖(galerkinLocalEigenbasis (P.K i₀) κ κ_tilde (V_h i₀) (hn i₀) k₀ :
        WeightedH10 (P.K i₀) κ)‖ = 0 := by
      rw [hbas0, norm_zero]
    rw [Submodule.norm_coe, hnorm] at hnorm0
    exact one_ne_zero hnorm0
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

private theorem multiscaleAuxSubspaceVH2_ne_bot_of_pos
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {ι_idx : Type*} [Fintype ι_idx]
    (P : CoarseMultiscalePartition Ω ι_idx)
    (κ κ_tilde : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    [IsSlabBoundedDomain Ω] [IsUniformlyEllipticOn Ω κ] [IsUniformlyEllipticOn Ω κ_tilde]
    [IsAlmostEverywherePartition P] [IsCoarseOversampling P]
    (V_h : ∀ i : ι_idx, Submodule ℝ (WeightedH10 (P.K i) κ))
    [∀ i : ι_idx, FiniteDimensional ℝ (V_h i)]
    {n : ι_idx → ℕ} (hn : ∀ i : ι_idx, Module.finrank ℝ (V_h i) = n i)
    (L : ι_idx → ℕ)
    {n₂ : ι_idx → ℕ}
    (hn₂ : ∀ i : ι_idx,
      Module.finrank ℝ (localGalerkinKernelSubspace P κ κ_tilde V_h hn L i) = n₂ i)
    (J : ι_idx → ℕ) (i₀ : ι_idx) (hJi₀ : 0 < J i₀) (hn₂i₀ : 0 < n₂ i₀) :
    multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J ≠ ⊥ := by
  let k₀ : Fin (n₂ i₀) := ⟨0, hn₂i₀⟩
  let ζ₀ := cem2LocalBasisFun P κ κ_tilde V_h hn L hn₂ J i₀ k₀
  have hmem : ζ₀ ∈ multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J :=
    cem2LocalBasisFun_mem_multiscaleAuxSubspaceVH2 P κ κ_tilde V_h hn L hn₂ J i₀ k₀ hJi₀
  have hne : ζ₀ ≠ 0 := by
    intro h0
    let ξ₀ := embedLocalToGlobal (P.K_subset i₀) κ
      (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i₀ k₀ : WeightedH10 (P.K i₀) κ)
    have hξ₀ : ξ₀ ∈ globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J :=
      embedLocalToGlobal_mem_globalAux2Subspace P κ κ_tilde V_h hn L hn₂ J i₀
        (galerkinLocal2Eigenbasis_mem_localAux2Subspace P κ κ_tilde V_h hn L hn₂ J i₀ k₀ hJi₀)
    have heq := cem2LocalBasisFun_aux2_eq P κ κ_tilde V_h hn L hn₂ J i₀ k₀ hξ₀
    have hlhs : ⟪weightedValueL Ω κ ζ₀, weightedValueL Ω κ ξ₀⟫_ℝ = 0 := by
      rw [h0, map_zero, inner_zero_left]
    have hrhs_pos : 0 < ⟪weightedValueL Ω κ ξ₀, weightedValueL Ω κ ξ₀⟫_ℝ := by
      have hsub : ⟪weightedValueL Ω κ ξ₀, weightedValueL Ω κ ξ₀⟫_ℝ =
          ⟪weightedValueL (P.K i₀) κ
            (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i₀ k₀ : WeightedH10 (P.K i₀) κ),
            weightedValueL (P.K i₀) κ
            (galerkinLocal2Eigenbasis P κ κ_tilde V_h hn L hn₂ i₀ k₀ :
              WeightedH10 (P.K i₀) κ)⟫_ℝ :=
        (congrArg₂ (inner ℝ)
          (weightedValueL_embedLocalToGlobal (P.K_subset i₀) κ _)
          (weightedValueL_embedLocalToGlobal (P.K_subset i₀) κ _)).trans
          (inner_l2SubdomainEmbed (P.K_subset i₀) _ _)
      rw [hsub]
      exact inner_val_galerkinLocal2Eigenbasis_self_pos P κ κ_tilde V_h hn L hn₂ i₀ k₀
    linarith [hlhs, heq]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

end AbstractNonDegeneracy

/-! ### 4. Two-dimensional local spaces `V_h`, `n₂ ≥ 1`, and nontrivial `V_cem`, `V_{H,2}` -/

section ConcreteSubspaces

private theorem exists_dyadic_two_disjoint_bumps (i : Fin 2 × Fin 2) :
    ∃ u₀ u₁ : WeightedH10 (dyadicPartition2D.K i) highContrastChannelKappa,
      weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa u₀ ≠ 0 ∧
      weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa u₁ ≠ 0 ∧
      ⟪weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa u₀,
        weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa u₁⟫_ℝ = 0 ∧
      (∀ᵐ x ∂volume.restrict (dyadicPartition2D.K i : Set (EuclideanSpace ℝ (Fin 2))),
        |(weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa u₀ : _ → ℝ) x| ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (dyadicPartition2D.K i : Set (EuclideanSpace ℝ (Fin 2))),
        |(weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa u₁ : _ → ℝ) x| ≤ 1) := by
  have hp₁ : dyadicPoint i (1 / 6) ∈ dyadicPartition2D.K i :=
    dyadicPoint_mem i (by norm_num) (by norm_num)
  have hp₂ : dyadicPoint i (1 / 3) ∈ dyadicPartition2D.K i :=
    dyadicPoint_mem i (by norm_num) (by norm_num)
  have hne : dyadicPoint i (1 / 6) ≠ dyadicPoint i (1 / 3) := by
    rcases i with ⟨i₀, i₁⟩
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    fin_cases i₀ <;> simp [dyadicPoint] at h0
  exact exists_two_disjoint_bumps_on (S := dyadicPartition2D.K i) highContrastChannelKappa
    hp₁ hp₂ hne

/-- Local smooth compactly supported basis pair on coarse block `dyadicPartition2D.K i`. -/
def dyadicLocalBasisFun (i : Fin 2 × Fin 2) :
    Fin 2 → WeightedH10 (dyadicPartition2D.K i) highContrastChannelKappa :=
  fun k ↦ if k = 0 then (exists_dyadic_two_disjoint_bumps i).choose
    else (exists_dyadic_two_disjoint_bumps i).choose_spec.choose

private lemma dyadicLocalBasisFun_zero (i : Fin 2 × Fin 2) :
    dyadicLocalBasisFun i 0 = (exists_dyadic_two_disjoint_bumps i).choose :=
  rfl

private lemma dyadicLocalBasisFun_one (i : Fin 2 × Fin 2) :
    dyadicLocalBasisFun i 1 = (exists_dyadic_two_disjoint_bumps i).choose_spec.choose := by
  dsimp only [dyadicLocalBasisFun]
  simp

private lemma linearIndependent_dyadicLocalBasisFun (i : Fin 2 × Fin 2) :
    LinearIndependent ℝ (dyadicLocalBasisFun i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum k
  let val := weightedValueL (dyadicPartition2D.K i) highContrastChannelKappa
  let v₀ : Lp ℝ 2 (volume.restrict (dyadicPartition2D.K i : Set (EuclideanSpace ℝ (Fin 2)))) :=
    val (dyadicLocalBasisFun i 0)
  let v₁ : Lp ℝ 2 (volume.restrict (dyadicPartition2D.K i : Set (EuclideanSpace ℝ (Fin 2)))) :=
    val (dyadicLocalBasisFun i 1)
  have hspec := (exists_dyadic_two_disjoint_bumps i).choose_spec.choose_spec
  have hne0 : v₀ ≠ 0 := by
    dsimp only [v₀, val]; rw [dyadicLocalBasisFun_zero]; exact hspec.1
  have hne1 : v₁ ≠ 0 := by
    dsimp only [v₁, val]; rw [dyadicLocalBasisFun_one]; exact hspec.2.1
  have horth01 : ⟪v₀, v₁⟫_ℝ = 0 := by
    dsimp only [v₀, v₁, val]; rw [dyadicLocalBasisFun_zero, dyadicLocalBasisFun_one]
    exact hspec.2.2.1
  have horth10 : ⟪v₁, v₀⟫_ℝ = 0 := (real_inner_comm v₀ v₁).trans horth01
  have hval_sum : c 0 • v₀ + c 1 • v₁ = 0 := by
    have hv := congrArg val hsum
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, map_zero] at hv
    exact hv
  have hself0 : ⟪v₀, v₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hne0
  have hself1 : ⟪v₁, v₁⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hne1
  match k with
  | 0 =>
    have hi := congrArg (⟪·, v₀⟫_ℝ) hval_sum
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth10, mul_zero, add_zero,
      inner_zero_left] at hi
    exact (mul_eq_zero.mp hi).resolve_right hself0
  | 1 =>
    have hi := congrArg (⟪·, v₁⟫_ℝ) hval_sum
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth01, mul_zero, zero_add,
      inner_zero_left] at hi
    exact (mul_eq_zero.mp hi).resolve_right hself1

/-- Concrete two-dimensional local Galerkin subspace `V_h i` on coarse block `K i`. -/
def dyadicLocalSpace (i : Fin 2 × Fin 2) :
    Submodule ℝ (WeightedH10 (dyadicPartition2D.K i) highContrastChannelKappa) :=
  Submodule.span ℝ (Set.range (dyadicLocalBasisFun i))

theorem dyadicLocalSpace_def (i : Fin 2 × Fin 2) :
    dyadicLocalSpace i = Submodule.span ℝ (Set.range (dyadicLocalBasisFun i)) := by
  unfold dyadicLocalSpace
  rfl

theorem dyadicLocalBasisFun_mem_dyadicLocalSpace (i : Fin 2 × Fin 2) (k : Fin 2) :
    dyadicLocalBasisFun i k ∈ dyadicLocalSpace i := by
  rw [dyadicLocalSpace_def]
  exact Submodule.subset_span ⟨k, rfl⟩

instance instFiniteDimensionalDyadicLocalSpace (i : Fin 2 × Fin 2) :
    FiniteDimensional ℝ (dyadicLocalSpace i) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem finrank_dyadicLocalSpace (i : Fin 2 × Fin 2) :
    Module.finrank ℝ (dyadicLocalSpace i) = 2 := by
  unfold dyadicLocalSpace
  rw [finrank_span_eq_card (linearIndependent_dyadicLocalBasisFun i), Fintype.card_fin]

/-- Zero-extending any basis function `dyadicLocalBasisFun i k` to `unitSquare2D` produces an
`L^∞`-bounded function on `unitSquare2D`. -/
theorem memLp_top_weightedValueL_embed_dyadicLocalBasisFun (i : Fin 2 × Fin 2) (k : Fin 2) :
    MemLp ((weightedValueL unitSquare2D highContrastChannelKappa
        (embedLocalToGlobal (dyadicPartition2D.K_subset i) highContrastChannelKappa
          (dyadicLocalBasisFun i k)) : EuclideanSpace ℝ (Fin 2) → ℝ))
      ⊤ (volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let K_i : Opens (EuclideanSpace ℝ (Fin (1 + 1))) := dyadicPartition2D.K i
  have hspec := (exists_dyadic_two_disjoint_bumps i).choose_spec.choose_spec
  have hloc_bound :
      ∀ᵐ x ∂volume.restrict (K_i : Set (EuclideanSpace ℝ (Fin (1 + 1)))),
        |(weightedValueL K_i highContrastChannelKappa (dyadicLocalBasisFun i k) : _ → ℝ) x| ≤
          1 := by
    match k with
    | 0 => rw [dyadicLocalBasisFun_zero]; exact hspec.2.2.2.1
    | 1 => rw [dyadicLocalBasisFun_one]; exact hspec.2.2.2.2
  have hae_val : (weightedValueL unitSquare2D highContrastChannelKappa
        (embedLocalToGlobal (dyadicPartition2D.K_subset i) highContrastChannelKappa
          (dyadicLocalBasisFun i k)) : _ → ℝ)
      =ᵐ[volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin (1 + 1))))]
      (K_i : Set (EuclideanSpace ℝ (Fin (1 + 1)))).indicator
        (weightedValueL K_i highContrastChannelKappa (dyadicLocalBasisFun i k) : _ → ℝ) := by
    rw [weightedValueL_embedLocalToGlobal]
    exact coeFn_l2SubdomainEmbed (dyadicPartition2D.K_subset i) _
  have hae_imp :
      ∀ᵐ x ∂volume.restrict (unitSquare2D : Set (EuclideanSpace ℝ (Fin (1 + 1)))),
        x ∈ (K_i : Set (EuclideanSpace ℝ (Fin (1 + 1)))) →
          |(weightedValueL K_i highContrastChannelKappa (dyadicLocalBasisFun i k) : _ → ℝ) x| ≤
            1 := by
    refine (ae_restrict_iff' K_i.isOpen.measurableSet).mp ?_
    rw [Measure.restrict_restrict_of_subset (dyadicPartition2D.K_subset i)]
    exact hloc_bound
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 ?_
  filter_upwards [hae_val, hae_imp] with x hxeq hximp
  rw [Real.norm_eq_abs, hxeq]
  by_cases hxK : x ∈ (K_i : Set (EuclideanSpace ℝ (Fin (1 + 1))))
  · rw [Set.indicator_of_mem hxK]
    exact hximp hxK
  · rw [Set.indicator_of_notMem hxK, abs_zero]
    exact zero_le_one

/-- Rank-nullity bound showing the local Galerkin kernel space
`V_h(K_i) ∩ Ṽ` has dimension at least `1` on every dyadic coarse block (`L = 1`, `n = 2`). -/
theorem one_le_dyadicKernelDim (i : Fin 2 × Fin 2) :
    1 ≤ Module.finrank ℝ (localGalerkinKernelSubspace dyadicPartition2D highContrastChannelKappa
      highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) i) :=
  one_le_finrank_localGalerkinKernelSubspace_of_two dyadicPartition2D highContrastChannelKappa
    highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ rfl) i

/-- Non-degeneracy of the concrete CEM subspace: `V_cem ≠ ⊥`. -/
theorem dyadicVcem_ne_bot :
    cemSubspaceVcem dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
      dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) ≠ ⊥ :=
  cemSubspaceVcem_ne_bot_of_pos dyadicPartition2D highContrastChannelKappa
    highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
    (0, 0) one_pos (by norm_num)

/-- Non-degeneracy of the concrete second multiscale subspace: `V_{H,2} ≠ ⊥`. -/
theorem dyadicVH2_ne_bot :
    multiscaleAuxSubspaceVH2 dyadicPartition2D highContrastChannelKappa highContrastAuxKappaTilde
      dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1) ≠ ⊥ :=
  multiscaleAuxSubspaceVH2_ne_bot_of_pos dyadicPartition2D highContrastChannelKappa
    highContrastAuxKappaTilde dyadicLocalSpace finrank_dyadicLocalSpace (fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ 1) (0, 0) one_pos (one_le_dyadicKernelDim (0, 0))

end ConcreteSubspaces

end Papers.arxiv_2110_13248
