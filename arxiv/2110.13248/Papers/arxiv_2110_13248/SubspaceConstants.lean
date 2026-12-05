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

public import PaperLib.Analysis.InnerProductSpace.StrengthenedCauchySchwarz
public import Papers.arxiv_2110_13248.VariationalPotentials
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

/-!
# Strengthened Cauchy–Schwarz and Subspace Splitting Constants

This module develops the strengthened Cauchy–Schwarz subspace cosine constant `γ` (via
`PaperLib.Analysis.InnerProductSpace.StrengthenedCauchySchwarz`), the two-subspace norm
inequalities, the cross-variation constant `C₂(ξ)`, and the subspace Rayleigh quotient supremum
used in the partially explicit time-fractional stability analysis (`arXiv:2110.13248v1`).

## Main declarations

- **Strengthened Cauchy–Schwarz & subspace cosine**: `subspaceCosine`,
  `subspaceCosine_def`, `subspaceCosine_eq_sSup_abs`, `subspaceCosine_nonneg`,
  `subspaceCosine_le_one`, `subspaceCosine_comm`, `subspaceCosine_eq_zero_of_ortho`,
  `abs_inner_le_subspaceCosine`, `subspaceCosine_eq_norm_cosThetaMap`, `subspaceCosine_lt_one`,
  `one_sub_subspaceCosine_mul_le_norm_add_sq`, `norm_add_sq_le_one_add_subspaceCosine_mul`.
- **Cross-variation & subspace Rayleigh constants**: `crossVariationConst`,
  `crossVariationConst_nonneg`, `abs_secondVariation_le_crossVariationConst`,
  `crossVariationConst_le_upper`, `subspaceRayleighSup`, `subspaceRayleighSup_nonneg`,
  `bddAbove_rayleighImage`, `norm_sq_le_subspaceRayleighSup_mul`.

## Source correspondence

- Section 3.3 (`paper1.tex`, lines 403–415, 444–448, 481–522):
  strengthened Cauchy–Schwarz constant `γ < 1` (`subspaceCosine`, `subspaceCosine_lt_one`),
  cross-variation constant `C₂(ξ) ≤ C(ξ)` (`crossVariationConst`, `crossVariationConst_le_upper`),
  and subspace Rayleigh quotient supremum (`subspaceRayleighSup`,
  `norm_sq_le_subspaceRayleighSup_mul`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2110_13248

/-! ### 1. Strengthened Cauchy–Schwarz inequality and subspace cosine -/

section SubspaceCosine

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The cosine constant `γ` between two subspaces `V₁, V₂ ≤ V` with respect to the pivot-space
inner product induced by `ι : V →L[ℝ] H`, realized via `Submodule.strengthenedCauchySchwarzConst`
on their pivot-space images `V₁.map ι.toLinearMap` and `V₂.map ι.toLinearMap`. -/
def subspaceCosine (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) : ℝ :=
  (V₁.map ι.toLinearMap).strengthenedCauchySchwarzConst (V₂.map ι.toLinearMap)

/-- Definitional unfolding of `subspaceCosine`. -/
theorem subspaceCosine_def (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    subspaceCosine ι V₁ V₂ =
      (V₁.map ι.toLinearMap).strengthenedCauchySchwarzConst (V₂.map ι.toLinearMap) :=
  (rfl)

/-- Supremum formula for `subspaceCosine`:
`γ = sup { |⟪ι v₁, ι v₂⟫_ℝ| / (‖ι v₁‖ ‖ι v₂‖) | v₁ ∈ V₁, v₂ ∈ V₂, ι v₁ ≠ 0, ι v₂ ≠ 0 }`. -/
theorem subspaceCosine_eq_sSup_abs (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    subspaceCosine ι V₁ V₂ =
      sSup ((fun p : V × V ↦ |⟪ι p.1, ι p.2⟫_ℝ| / (‖ι p.1‖ * ‖ι p.2‖)) ''
        {p : V × V | p.1 ∈ V₁ ∧ p.2 ∈ V₂ ∧ ι p.1 ≠ 0 ∧ ι p.2 ≠ 0}) := by
  rw [subspaceCosine_def, Submodule.strengthenedCauchySchwarzConst_eq_sSup_abs]
  congr 1
  ext r
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hw₁0, hw₂0, rfl⟩
    obtain ⟨v₁, hv₁, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨v₂, hv₂, rfl⟩ := Submodule.mem_map.mp hw₂
    exact ⟨(v₁, v₂), ⟨hv₁, hv₂, hw₁0, hw₂0⟩, rfl⟩
  · rintro ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂, hv₁0, hv₂0⟩, rfl⟩
    exact ⟨ι v₁, Submodule.mem_map_of_mem hv₁, ι v₂, Submodule.mem_map_of_mem hv₂,
      hv₁0, hv₂0, rfl⟩

private lemma mem_unitSphere_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']

/-- Nonnegativity `0 ≤ γ` of the subspace cosine constant. -/
theorem subspaceCosine_nonneg (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    0 ≤ subspaceCosine ι V₁ V₂ :=
  Submodule.strengthenedCauchySchwarzConst_nonneg _ _

/-- Standard Cauchy–Schwarz upper bound `γ ≤ 1` on the subspace cosine constant. -/
theorem subspaceCosine_le_one (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    subspaceCosine ι V₁ V₂ ≤ 1 :=
  Submodule.strengthenedCauchySchwarzConst_le_one _ _

/-- Symmetry of the subspace cosine constant in the two subspaces. -/
theorem subspaceCosine_comm (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    subspaceCosine ι V₁ V₂ = subspaceCosine ι V₂ V₁ :=
  Submodule.strengthenedCauchySchwarzConst_comm _ _

@[simp]
theorem subspaceCosine_bot_left (ι : V →L[ℝ] H) (V₂ : Submodule ℝ V) :
    subspaceCosine ι ⊥ V₂ = 0 := by
  simp [subspaceCosine]

@[simp]
theorem subspaceCosine_bot_right (ι : V →L[ℝ] H) (V₁ : Submodule ℝ V) :
    subspaceCosine ι V₁ ⊥ = 0 := by
  simp [subspaceCosine]

/-- If `ι(V₁)` and `ι(V₂)` are pairwise orthogonal in `H`, then `subspaceCosine ι V₁ V₂ = 0`. -/
theorem subspaceCosine_eq_zero_of_ortho {ι : V →L[ℝ] H} {V₁ V₂ : Submodule ℝ V}
    (horth : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ⟪ι v₁, ι v₂⟫_ℝ = 0) :
    subspaceCosine ι V₁ V₂ = 0 := by
  refine Submodule.strengthenedCauchySchwarzConst_eq_zero_of_le_orthogonal _ _ ?_
  rintro w₁ hw₁ w₂ hw₂
  obtain ⟨v₁, hv₁, rfl⟩ := Submodule.mem_map.mp hw₁
  obtain ⟨v₂, hv₂, rfl⟩ := Submodule.mem_map.mp hw₂
  rw [real_inner_comm]
  exact horth v₁ hv₁ v₂ hv₂

/-- Fundamental inner-product inequality `|⟪ι v₁, ι v₂⟫_ℝ| ≤ γ ‖ι v₁‖ ‖ι v₂‖` for `v₁ ∈ V₁`
and `v₂ ∈ V₂`. -/
theorem abs_inner_le_subspaceCosine {ι : V →L[ℝ] H} {V₁ V₂ : Submodule ℝ V} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) :
    |⟪ι v₁, ι v₂⟫_ℝ| ≤ subspaceCosine ι V₁ V₂ * ‖ι v₁‖ * ‖ι v₂‖ :=
  Submodule.abs_inner_le_strengthenedCauchySchwarzConst_mul _ _
    (Submodule.mem_map_of_mem hv₁) (Submodule.mem_map_of_mem hv₂)

/-- **Bridge to `Submodule.cosThetaMap`**: when the pivot-space images `W₁ = V₁.map ι.toLinearMap`
and `W₂ = V₂.map ι.toLinearMap` admit orthogonal projections in `H`, the subspace cosine constant
`subspaceCosine ι V₁ V₂` coincides with the operator norm `‖W₁.cosThetaMap W₂‖` of the
cross-projection `P_{W₂} P_{W₁}`. -/
theorem subspaceCosine_eq_norm_cosThetaMap (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    [(V₁.map ι.toLinearMap).HasOrthogonalProjection]
    [(V₂.map ι.toLinearMap).HasOrthogonalProjection] :
    subspaceCosine ι V₁ V₂ = ‖(V₁.map ι.toLinearMap).cosThetaMap (V₂.map ι.toLinearMap)‖ := by
  set W₁ : Submodule ℝ H := V₁.map ι.toLinearMap
  set W₂ : Submodule ℝ H := V₂.map ι.toLinearMap
  refine le_antisymm ?_ ?_
  · rw [subspaceCosine_def, Submodule.strengthenedCauchySchwarzConst_le_iff _ _ (norm_nonneg _)]
    intro w₁ hw₁ w₂ hw₂
    have hinner : ⟪w₁, w₂⟫_ℝ = ⟪W₁.cosThetaMap W₂ w₁, w₂⟫_ℝ := by
      calc
        ⟪w₁, w₂⟫_ℝ = ⟪w₁, W₂.starProjection w₂⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hw₂]
        _ = ⟪W₂.starProjection w₁, w₂⟫_ℝ :=
          (Submodule.inner_starProjection_left_eq_right W₂ w₁ w₂).symm
        _ = ⟪W₂.starProjection (W₁.starProjection w₁), w₂⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hw₁]
        _ = ⟪W₁.cosThetaMap W₂ w₁, w₂⟫_ℝ := by rw [Submodule.cosThetaMap_apply]
    rw [hinner]
    calc
      |⟪W₁.cosThetaMap W₂ w₁, w₂⟫_ℝ| ≤ ‖W₁.cosThetaMap W₂ w₁‖ * ‖w₂‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖W₁.cosThetaMap W₂‖ * ‖w₁‖) * ‖w₂‖ := by
          gcongr; exact (W₁.cosThetaMap W₂).le_opNorm w₁
  · refine ContinuousLinearMap.opNorm_le_bound _ (subspaceCosine_nonneg ι V₁ V₂) fun x ↦ ?_
    rw [Submodule.cosThetaMap_apply]
    set u₁ : H := W₁.starProjection x
    set u₂ : H := W₂.starProjection u₁
    have hu₁ : u₁ ∈ W₁ := W₁.starProjection_apply_mem x
    have hu₂ : u₂ ∈ W₂ := W₂.starProjection_apply_mem u₁
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := Submodule.mem_map.mp hu₁
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := Submodule.mem_map.mp hu₂
    rcases (norm_nonneg u₂).eq_or_lt with hu₂0 | hu₂_pos
    · rw [← hu₂0]
      exact mul_nonneg (subspaceCosine_nonneg ι V₁ V₂) (norm_nonneg x)
    have hinner : ‖u₂‖ * ‖u₂‖ = ⟪u₁, u₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_mul_norm u₂]
      calc
        ⟪W₂.starProjection u₁, u₂⟫_ℝ = ⟪u₁, W₂.starProjection u₂⟫_ℝ :=
          Submodule.inner_starProjection_left_eq_right W₂ u₁ u₂
        _ = ⟪u₁, u₂⟫_ℝ := by rw [Submodule.starProjection_eq_self_iff.mpr hu₂]
    have hsq : ‖u₂‖ * ‖u₂‖ ≤ (subspaceCosine ι V₁ V₂ * ‖x‖) * ‖u₂‖ := by
      calc
        ‖u₂‖ * ‖u₂‖ = |⟪u₁, u₂⟫_ℝ| := by
            rw [← hinner, abs_of_nonneg (mul_nonneg (norm_nonneg u₂) (norm_nonneg u₂))]
        _ = |⟪ι v₁, ι v₂⟫_ℝ| := by rw [← hv₁_eq, ← hv₂_eq]; rfl
        _ ≤ subspaceCosine ι V₁ V₂ * ‖ι v₁‖ * ‖ι v₂‖ := abs_inner_le_subspaceCosine hv₁ hv₂
        _ = subspaceCosine ι V₁ V₂ * ‖u₁‖ * ‖u₂‖ := by rw [← hv₁_eq, ← hv₂_eq]; rfl
        _ ≤ subspaceCosine ι V₁ V₂ * ‖x‖ * ‖u₂‖ := by
            have hγ := subspaceCosine_nonneg ι V₁ V₂
            have hx := W₁.norm_starProjection_apply_le x
            gcongr
    exact le_of_mul_le_mul_right hsq hu₂_pos

/-- **Strengthened Cauchy–Schwarz inequality**: if `V₁` and `V₂` are finite-dimensional subspaces
of `V` with `V₁ ⊓ V₂ = ⊥` (`Disjoint V₁ V₂`) and `ι : V →L[ℝ] H` is injective, then
`subspaceCosine ι V₁ V₂ < 1`. -/
theorem subspaceCosine_lt_one {ι : V →L[ℝ] H} {V₁ V₂ : Submodule ℝ V}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (hι : Function.Injective ι) (hdisj : Disjoint V₁ V₂) :
    subspaceCosine ι V₁ V₂ < 1 := by
  have : FiniteDimensional ℝ (V₁.map ι.toLinearMap) := Module.Finite.map V₁ ι.toLinearMap
  have : FiniteDimensional ℝ (V₂.map ι.toLinearMap) := Module.Finite.map V₂ ι.toLinearMap
  have hWdisj : (V₁.map ι.toLinearMap) ⊓ (V₂.map ι.toLinearMap) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy₁, hy₂⟩
    obtain ⟨v₁, hv₁, rfl⟩ := Submodule.mem_map.mp hy₁
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := Submodule.mem_map.mp hy₂
    obtain rfl : v₁ = v₂ := hι hv₂_eq.symm
    simp [Submodule.disjoint_def.mp hdisj v₁ hv₁ hv₂]
  exact Submodule.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional _ _ hWdisj

/-- **Lower two-subspace norm bound**: for `v₁ ∈ V₁` and `v₂ ∈ V₂`,
`(1 - γ) (‖ι v₁‖² + ‖ι v₂‖²) ≤ ‖ι (v₁ + v₂)‖²`. -/
theorem one_sub_subspaceCosine_mul_le_norm_add_sq {ι : V →L[ℝ] H} {V₁ V₂ : Submodule ℝ V}
    {v₁ v₂ : V} (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) :
    (1 - subspaceCosine ι V₁ V₂) * (‖ι v₁‖ ^ 2 + ‖ι v₂‖ ^ 2) ≤ ‖ι (v₁ + v₂)‖ ^ 2 := by
  rw [map_add]
  exact Submodule.one_sub_strengthenedCauchySchwarzConst_mul_le_norm_add_sq _ _
    (Submodule.mem_map_of_mem hv₁) (Submodule.mem_map_of_mem hv₂)

/-- **Upper two-subspace norm bound**: for `v₁ ∈ V₁` and `v₂ ∈ V₂`,
`‖ι (v₁ + v₂)‖² ≤ (1 + γ) (‖ι v₁‖² + ‖ι v₂‖²)`. -/
theorem norm_add_sq_le_one_add_subspaceCosine_mul {ι : V →L[ℝ] H} {V₁ V₂ : Submodule ℝ V}
    {v₁ v₂ : V} (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) :
    ‖ι (v₁ + v₂)‖ ^ 2 ≤ (1 + subspaceCosine ι V₁ V₂) * (‖ι v₁‖ ^ 2 + ‖ι v₂‖ ^ 2) := by
  rw [map_add]
  exact Submodule.norm_add_sq_le_one_add_strengthenedCauchySchwarzConst_mul _ _
    (Submodule.mem_map_of_mem hv₁) (Submodule.mem_map_of_mem hv₂)

end SubspaceCosine

/-! ### 2. Cross-variation constant and subspace Rayleigh supremum -/

section CrossVariation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cross-variation constant `C₂(ξ)` of a functional `F : V → ℝ` between subspaces
`V_H, V₂ ≤ V` at `ξ : V`:
`C₂(ξ) = sup { δ²F(ξ)(v, w) / (‖v‖ ‖w‖) | v ∈ V_H, w ∈ V₂, v ≠ 0, w ≠ 0 }`. -/
def crossVariationConst (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) : ℝ :=
  sSup ((fun p : V × V ↦ secondVariation F ξ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) ''
    {p : V × V | p.1 ∈ V_H ∧ p.2 ∈ V₂ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0})

/-- Definitional unfolding of `crossVariationConst`. -/
theorem crossVariationConst_def (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    crossVariationConst F V_H V₂ ξ =
      sSup ((fun p : V × V ↦ secondVariation F ξ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) ''
        {p : V × V | p.1 ∈ V_H ∧ p.2 ∈ V₂ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) :=
  (rfl)

private lemma bddAbove_crossVariation_image (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    BddAbove ((fun p : V × V ↦ secondVariation F ξ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) ''
      {p : V × V | p.1 ∈ V_H ∧ p.2 ∈ V₂ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
  refine ⟨‖secondVariation F ξ‖, ?_⟩
  rintro _ ⟨⟨v, w⟩, ⟨-, -, hv0, hw0⟩, rfl⟩
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hw0)), ← mul_assoc]
  exact (le_abs_self _).trans (abs_secondVariation_le_opNorm F ξ v w)

/-- Nonnegativity `0 ≤ C₂(ξ)` of the cross-variation constant (by sign symmetry on `V_H`). -/
theorem crossVariationConst_nonneg (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    0 ≤ crossVariationConst F V_H V₂ ξ := by
  set T : Set (V × V) := {p : V × V | p.1 ∈ V_H ∧ p.2 ∈ V₂ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}
  set q : V × V → ℝ := fun p ↦ secondVariation F ξ p.1 p.2 / (‖p.1‖ * ‖p.2‖)
  rw [crossVariationConst_def]
  change 0 ≤ sSup (q '' T)
  by_cases hT : T.Nonempty
  · obtain ⟨⟨v, w⟩, ⟨hv, hw, hv0, hw0⟩⟩ := hT
    have h1 := le_csSup (bddAbove_crossVariation_image F V_H V₂ ξ)
      ⟨(v, w), ⟨hv, hw, hv0, hw0⟩, rfl⟩
    have h2 := le_csSup (bddAbove_crossVariation_image F V_H V₂ ξ)
      ⟨(-v, w), ⟨V_H.neg_mem hv, hw, neg_ne_zero.mpr hv0, hw0⟩, rfl⟩
    have hneg : q (-v, w) = -q (v, w) := by simp [q, neg_div]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hT, Set.image_empty, Real.sSup_empty]

/-- Cross-variation bilinear estimate `|δ²F(ξ)(v, w)| ≤ C₂(ξ) ‖v‖ ‖w‖` for `v ∈ V_H` and
`w ∈ V₂`. -/
theorem abs_secondVariation_le_crossVariationConst (F : V → ℝ) {V_H V₂ : Submodule ℝ V} (ξ : V)
    {v w : V} (hv : v ∈ V_H) (hw : w ∈ V₂) :
    |secondVariation F ξ v w| ≤ crossVariationConst F V_H V₂ ξ * ‖v‖ * ‖w‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  by_cases hw0 : w = 0
  · simp [hw0]
  have hpos : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hw0)
  have h1 : secondVariation F ξ v w / (‖v‖ * ‖w‖) ≤ crossVariationConst F V_H V₂ ξ :=
    le_csSup (bddAbove_crossVariation_image F V_H V₂ ξ) ⟨(v, w), ⟨hv, hw, hv0, hw0⟩, rfl⟩
  have h2 : (-secondVariation F ξ v w) / (‖v‖ * ‖w‖) ≤ crossVariationConst F V_H V₂ ξ := by
    have hneg : secondVariation F ξ (-v) w / (‖-v‖ * ‖w‖) ≤ crossVariationConst F V_H V₂ ξ :=
      le_csSup (bddAbove_crossVariation_image F V_H V₂ ξ)
        ⟨(-v, w), ⟨V_H.neg_mem hv, hw, neg_ne_zero.mpr hv0, hw0⟩, rfl⟩
    simpa only [map_neg, neg_apply, norm_neg] using hneg
  have habs : |secondVariation F ξ v w| / (‖v‖ * ‖w‖) ≤ crossVariationConst F V_H V₂ ξ := by
    rcases abs_cases (secondVariation F ξ v w) with ⟨hEq, -⟩ | ⟨hEq, -⟩ <;> rwa [hEq]
  rw [mul_assoc]
  exact (div_le_iff₀ hpos).mp habs

/-- For any diffusion potential `IsDiffusionPotential F c C`, the cross-variation constant
satisfies `C₂(ξ) ≤ C(ξ)`. -/
theorem crossVariationConst_le_upper {F C : V → ℝ} (c : V → ℝ) [hF : IsDiffusionPotential F c C]
    (V_H V₂ : Submodule ℝ V) (ξ : V) :
    crossVariationConst F V_H V₂ ξ ≤ C ξ := by
  apply Real.sSup_le _ (hF.upper_nonneg ξ)
  rintro _ ⟨⟨v, w⟩, ⟨-, -, hv0, hw0⟩, rfl⟩
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hw0))]
  calc
    secondVariation F ξ v w ≤ |secondVariation F ξ v w| := le_abs_self _
    _ ≤ C ξ * ‖w‖ * ‖v‖ := hF.secondVariation_bounded ξ v w
    _ = C ξ * (‖v‖ * ‖w‖) := by ring

end CrossVariation

section SubspaceRayleigh

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subspace Rayleigh quotient supremum of a subspace `V₂ ≤ V` relative to the pivot norm
`‖ι ·‖`:
`sup { ‖v₂‖² / ‖ι v₂‖² | v₂ ∈ V₂, ι v₂ ≠ 0 }`. -/
def subspaceRayleighSup (ι : V →L[ℝ] H) (V₂ : Submodule ℝ V) : ℝ :=
  sSup ((fun v₂ : V ↦ ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2) '' {v₂ : V | v₂ ∈ V₂ ∧ ι v₂ ≠ 0})

/-- Definitional unfolding of `subspaceRayleighSup`. -/
theorem subspaceRayleighSup_def (ι : V →L[ℝ] H) (V₂ : Submodule ℝ V) :
    subspaceRayleighSup ι V₂ =
      sSup ((fun v₂ : V ↦ ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2) '' {v₂ : V | v₂ ∈ V₂ ∧ ι v₂ ≠ 0}) :=
  (rfl)

/-- Nonnegativity of `subspaceRayleighSup`. -/
theorem subspaceRayleighSup_nonneg (ι : V →L[ℝ] H) (V₂ : Submodule ℝ V) :
    0 ≤ subspaceRayleighSup ι V₂ := by
  apply Real.sSup_nonneg; rintro _ ⟨v₂, -, rfl⟩; positivity

@[simp]
theorem subspaceRayleighSup_bot (ι : V →L[ℝ] H) :
    subspaceRayleighSup ι ⊥ = 0 := by
  have hempty : {v₂ : V | v₂ ∈ (⊥ : Submodule ℝ V) ∧ ι v₂ ≠ 0} = ∅ := by
    ext v₂; simp +contextual
  rw [subspaceRayleighSup_def, hempty, Set.image_empty, Real.sSup_empty]

/-- On a finite-dimensional subspace `V₂` under an injective continuous linear map `ι : V →L[ℝ] H`,
the set of Rayleigh quotients `{ ‖v₂‖² / ‖ι v₂‖² | v₂ ∈ V₂, ι v₂ ≠ 0 }` is bounded above. -/
theorem bddAbove_rayleighImage {ι : V →L[ℝ] H} {V₂ : Submodule ℝ V}
    [FiniteDimensional ℝ V₂] (hι : Function.Injective ι) :
    BddAbove ((fun v₂ : V ↦ ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2) '' {v₂ : V | v₂ ∈ V₂ ∧ ι v₂ ≠ 0}) := by
  set S : Set V₂ := Metric.sphere (0 : V₂) 1
  by_cases hS : S.Nonempty
  · have hcont : Continuous (fun u : V₂ ↦ ‖ι (u : V)‖ ^ 2) :=
      (continuous_norm.comp (ι.continuous.comp continuous_subtype_val)).pow 2
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : V₂) 1).exists_isMinOn hS hcont.continuousOn
    have hu₀_norm : ‖(u₀ : V)‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀S
    have hu₀_ne : (u₀ : V) ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    have hιu₀_ne : ι (u₀ : V) ≠ 0 := fun h0 ↦ hu₀_ne (hι (by simpa using h0))
    have hmin_pos : 0 < ‖ι (u₀ : V)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hιu₀_ne)
    refine ⟨(‖ι (u₀ : V)‖ ^ 2)⁻¹, ?_⟩
    rintro _ ⟨v₂, ⟨hv₂, hιv₂⟩, rfl⟩
    have hv₂0 : v₂ ≠ 0 := fun h0 ↦ hιv₂ (by simp [h0])
    have hv₂_sub : (⟨v₂, hv₂⟩ : V₂) ≠ 0 := Subtype.coe_ne_coe.mp hv₂0
    have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂0
    let u : V₂ := ‖(⟨v₂, hv₂⟩ : V₂)‖⁻¹ • ⟨v₂, hv₂⟩
    have hmin_u : ‖ι (u₀ : V)‖ ^ 2 ≤ ‖ι (u : V)‖ ^ 2 :=
      hu₀_min (mem_unitSphere_inv_norm_smul hv₂_sub)
    have hu_iota : ‖ι (u : V)‖ ^ 2 = ‖ι v₂‖ ^ 2 / ‖v₂‖ ^ 2 := by
      have hmap : ι (u : V) = ‖v₂‖⁻¹ • ι v₂ := by simp [u]
      rw [hmap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₂_pos), mul_pow, inv_pow,
        div_eq_inv_mul]
    rw [hu_iota, le_div_iff₀ (sq_pos_of_pos hv₂_pos)] at hmin_u
    rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hιv₂))]
    calc
      ‖v₂‖ ^ 2 = (‖ι (u₀ : V)‖ ^ 2)⁻¹ * (‖ι (u₀ : V)‖ ^ 2 * ‖v₂‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hmin_pos.ne', one_mul]
      _ ≤ (‖ι (u₀ : V)‖ ^ 2)⁻¹ * ‖ι v₂‖ ^ 2 := by gcongr
  · refine ⟨0, ?_⟩
    rintro _ ⟨v₂, ⟨hv₂, hιv₂⟩, rfl⟩
    have hv₂0 : v₂ ≠ 0 := fun h0 ↦ hιv₂ (by simp [h0])
    exact (hS ⟨‖(⟨v₂, hv₂⟩ : V₂)‖⁻¹ • ⟨v₂, hv₂⟩,
      mem_unitSphere_inv_norm_smul (Subtype.coe_ne_coe.mp hv₂0)⟩).elim

/-- **Inverse-type Rayleigh inequality**: on a finite-dimensional subspace `V₂ ≤ V` under an
injective pivot map `ι : V →L[ℝ] H`, every `v₂ ∈ V₂` satisfies
`‖v₂‖² ≤ subspaceRayleighSup ι V₂ * ‖ι v₂‖²`. -/
theorem norm_sq_le_subspaceRayleighSup_mul {ι : V →L[ℝ] H} {V₂ : Submodule ℝ V}
    [FiniteDimensional ℝ V₂] (hι : Function.Injective ι) {v₂ : V} (hv₂ : v₂ ∈ V₂) :
    ‖v₂‖ ^ 2 ≤ subspaceRayleighSup ι V₂ * ‖ι v₂‖ ^ 2 := by
  by_cases hv₂0 : v₂ = 0
  · simp [hv₂0]
  have hιv₂ : ι v₂ ≠ 0 := fun h0 ↦ hv₂0 (hι (by simpa using h0))
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hιv₂))).mp <|
    le_csSup (bddAbove_rayleighImage hι) ⟨v₂, ⟨hv₂, hιv₂⟩, rfl⟩

end SubspaceRayleigh

end Papers.arxiv_2110_13248
