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
public import Papers.arxiv_2110_13248.PartiallyExplicitStability
public import Papers.arxiv_2110_13248.WeightedSobolev

/-!
# Counterexample to the Section 3.3 Printed Stability Condition

This module constructs a concrete Sobolev-space counterexample demonstrating that the un-squared
stability condition printed in Section 3.3 of `arXiv:2110.13248v1`
(`(C̄₂ / c̄) * Λ₂ ≤ (1 - γ) / α₀ - B * (1 + γ)`, `paper1.tex`, lines 411–415, 505, 516, 521) is
insufficient for energy stability when `C̄₂ > 1`, whereas replacing `C̄₂ / c̄` by `C̄₂² / c̄` gives
the valid stability theorem `partially_explicit_energy_stability`.

On `V = WeightedH10 unitInterval1D (fun _ ↦ 1)` with pivot map
`ι = weightedValueL unitInterval1D (fun _ ↦ 1)` into `L²((0, 1))`, we take two nonzero disjoint-
support smooth bump functions `e₁, e₂ ∈ V`, normalize `v₂ := ‖ι e₂‖⁻¹ • e₂`, and set
`V₁ = span {e₁}`, `V₂ = span {v₂}`, `V_H = V₁ ⊔ V₂`, `Λ₂ = ‖v₂‖² > 0`, `μ = 2(Λ₂ + 2) / Λ₂ > 2`,
`F(u) = (μ / 2) ‖u‖²`, `g₀ = (Λ₂ + 1) • ι v₂`, `G(u) = (1 / 2) ‖ι u‖² - ⟪g₀, ι u⟫`, `α = 1 / 2`,
`dt = ((Γ(3 / 2) (Λ₂ + 1))⁻¹)²`, `u₁ ≡ 0`, `u₂(0) = 0`, `u₂(1) = v₂`. Then `γ = 0`, `c̄ = C̄₂ = μ`,
`α₀ = (Λ₂ + 1)⁻¹`, the printed condition holds with equality `Λ₂ ≤ Λ₂`, yet the discrete total
energy increases from `0` to `3 / 2`.

## Main declarations

- `subspaceCoercivityInf_const`, `subspaceRayleighSup_span_singleton`,
  `crossVariationConst_quadraticDiffusion`, `subspaceCrossBound_quadraticDiffusion`,
  `disjoint_span_singleton_of_inner_eq_zero`, `subspaceCosine_span_singleton_eq_zero`: exact
  formulas for splitting constants on one-dimensional spans and quadratic diffusion potentials.
- `partially_explicit_printed_counterexample_of_orthogonal_pair`: general counterexample
  construction from any injective pivot map `ι : V →L[ℝ] H` and `H`-orthogonal pair `(e₁, v₂)`.
- `exists_counterexample_printed_partially_explicit_stability`: concrete Sobolev witness on
  `WeightedH10 unitInterval1D (fun _ ↦ 1)` satisfying all hypotheses and the printed inequality of
  Section 3.3 while violating `F(u¹) + G(u¹) ≤ F(u⁰) + G(u⁰)` (`0 < 3 / 2`).
- `not_forall_partially_explicit_energy_stability_printed`: formal refutation of the universally
  quantified un-squared Section 3.3 stability statement on `WeightedH10 unitInterval1D (fun _ ↦ 1)`.

## Source correspondence

- Section 3.3 (`paper1.tex`, lines 411–415, 505, 515–521):
  printed Equation `(3.3)` (`\label{eq:stab_cond}`), unnumbered Young-inequality display
  (line 505), and Equation `(3.4)` (`\label{condition1}`).

## Formalization notes

Refutes the un-squared printed inequality `(C̄₂ / c̄) * Λ₂ ≤ (1 - γ) / α₀ - B * (1 + γ)` in
`paper1.tex` Equation `(3.3)` (lines 411–415), Equation `(3.4)` (lines 515–520), and lines 505,
521 (`arXiv:2110.13248v1`). The sharp corrected inequality uses `C̄₂² / c̄` as proved in
`partially_explicit_energy_stability`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open MeasureTheory NumericalAnalysis.CaputoL1
open scoped InnerProductSpace

/-! ### 1. Exact Splitting Constants on 1D Spans and Quadratic Diffusion -/

section SubspaceIdentities

/-- The uniform coercivity infimum of a constant coefficient function `fun _ ↦ c₀` over any
submodule `V_H` equals `c₀`. -/
theorem subspaceCoercivityInf_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c₀ : ℝ) (V_H : Submodule ℝ V) :
    subspaceCoercivityInf (fun _ ↦ c₀) V_H = c₀ := by
  have himg : (fun _ : V ↦ c₀) '' (V_H : Set V) = {c₀} := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, V_H.zero_mem, hx.symm⟩⟩
  rw [subspaceCoercivityInf_def, himg, csInf_singleton]

/-- On a one-dimensional subspace `V₂ = span {v₂}` with normalized pivot image `‖ι v₂‖ = 1`, the
subspace Rayleigh supremum equals `‖v₂‖ ^ 2`. -/
theorem subspaceRayleighSup_span_singleton {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {v₂ : V}
    (hιv₂ : ‖ι v₂‖ = 1) :
    subspaceRayleighSup ι (Submodule.span ℝ {v₂}) = ‖v₂‖ ^ 2 := by
  have hιv₂_ne : ι v₂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hιv₂
    exact zero_ne_one hιv₂
  have himg :
      (fun w : V ↦ ‖w‖ ^ 2 / ‖ι w‖ ^ 2) ''
          {w : V | w ∈ Submodule.span ℝ {v₂} ∧ ι w ≠ 0} =
        {‖v₂‖ ^ 2} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hw, hιw⟩, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hr0 : r ≠ 0 := by
        intro hr
        rw [hr, zero_smul, map_zero] at hιw
        exact hιw rfl
      rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, hιv₂, mul_one, mul_pow, sq_abs]
      field_simp
    · intro hx
      refine ⟨v₂, ⟨Submodule.subset_span (Set.mem_singleton v₂), hιv₂_ne⟩, ?_⟩
      rw [hιv₂, one_pow, div_one, hx]
  rw [subspaceRayleighSup_def, himg, csSup_singleton]

private theorem crossVariation_ratio_quadratic_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : ℝ} (hμ : 0 < μ) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    ∀ r ∈ (fun p : V × V ↦
        secondVariation (quadraticDiffusionPotential μ) ξ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) ''
        {p : V × V | p.1 ∈ V_H ∧ p.2 ∈ V₂ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0},
      r ≤ μ := by
  rintro _ ⟨⟨v, w⟩, ⟨_, _, hv0, hw0⟩, rfl⟩
  have hden : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hw0)
  rw [div_le_iff₀ hden, secondVariation_quadraticDiffusionPotential]
  calc
    μ * ⟪v, w⟫_ℝ ≤ μ * |⟪v, w⟫_ℝ| := mul_le_mul_of_nonneg_left (le_abs_self _) hμ.le
    _ ≤ μ * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) hμ.le

/-- Exact pointwise cross-variation constant `C₂(ξ) = μ` for `quadraticDiffusionPotential μ`
(`μ > 0`) whenever there exists a nonzero vector `v₂ ∈ V₂ ∩ V_H`. -/
theorem crossVariationConst_quadraticDiffusion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : ℝ} (hμ : 0 < μ) {V_H V₂ : Submodule ℝ V} {v₂ : V}
    (hv₂H : v₂ ∈ V_H) (hv₂ : v₂ ∈ V₂) (hv₂0 : v₂ ≠ 0) (ξ : V) :
    crossVariationConst (quadraticDiffusionPotential μ) V_H V₂ ξ = μ := by
  rw [crossVariationConst_def]
  refine le_antisymm
    (Real.sSup_le (crossVariation_ratio_quadratic_le hμ V_H V₂ ξ) hμ.le) ?_
  have hbdd :
      BddAbove ((fun p : V × V ↦
          secondVariation (quadraticDiffusionPotential μ) ξ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) ''
          {p : V × V | p.1 ∈ V_H ∧ p.2 ∈ V₂ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) :=
    ⟨μ, crossVariation_ratio_quadratic_le hμ V_H V₂ ξ⟩
  refine le_csSup hbdd ⟨(v₂, v₂), ⟨hv₂H, hv₂, hv₂0, hv₂0⟩, ?_⟩
  dsimp only
  have hnorm_ne : ‖v₂‖ ≠ 0 := norm_ne_zero_iff.mpr hv₂0
  rw [secondVariation_quadraticDiffusionPotential, real_inner_self_eq_norm_sq, ← sq]
  field_simp

/-- Boundedness of the image `{C₂(ξ) | ξ ∈ V_H}` for `quadraticDiffusionPotential μ` (`μ > 0`)
whenever `v₂ ∈ V₂ ∩ V_H` is nonzero. -/
theorem bddAbove_crossVariation_quadraticDiffusion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : ℝ} (hμ : 0 < μ) {V_H V₂ : Submodule ℝ V} {v₂ : V}
    (hv₂H : v₂ ∈ V_H) (hv₂ : v₂ ∈ V₂) (hv₂0 : v₂ ≠ 0) :
    BddAbove ((crossVariationConst (quadraticDiffusionPotential μ) V_H V₂) '' (V_H : Set V)) := by
  refine ⟨μ, ?_⟩
  rintro _ ⟨ξ, -, rfl⟩
  exact (crossVariationConst_quadraticDiffusion hμ hv₂H hv₂ hv₂0 ξ).le

/-- Exact uniform cross-variation bound `C̄₂ = μ` for `quadraticDiffusionPotential μ` (`μ > 0`)
whenever `v₂ ∈ V₂ ∩ V_H` is nonzero. -/
theorem subspaceCrossBound_quadraticDiffusion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : ℝ} (hμ : 0 < μ) {V_H V₂ : Submodule ℝ V} {v₂ : V}
    (hv₂H : v₂ ∈ V_H) (hv₂ : v₂ ∈ V₂) (hv₂0 : v₂ ≠ 0) :
    subspaceCrossBound (quadraticDiffusionPotential μ) V_H V₂ = μ := by
  have himg :
      (crossVariationConst (quadraticDiffusionPotential μ) V_H V₂) '' (V_H : Set V) = {μ} := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ξ, -, rfl⟩
      exact crossVariationConst_quadraticDiffusion hμ hv₂H hv₂ hv₂0 ξ
    · intro hx
      exact ⟨0, V_H.zero_mem, hx ▸ crossVariationConst_quadraticDiffusion hμ hv₂H hv₂ hv₂0 0⟩
  rw [subspaceCrossBound_def, himg, csSup_singleton]

/-- One-dimensional spans of `H`-orthogonal vectors with `ι v₂ ≠ 0` are disjoint submodules of
`V`. -/
theorem disjoint_span_singleton_of_inner_eq_zero {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
    {e₁ v₂ : V} (hιv₂ : ι v₂ ≠ 0) (horth : ⟪ι e₁, ι v₂⟫_ℝ = 0) :
    Disjoint (Submodule.span ℝ {e₁}) (Submodule.span ℝ {v₂}) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx₂
  have hinner : ⟪ι (a • e₁), ι v₂⟫_ℝ = ⟪ι (b • v₂), ι v₂⟫_ℝ := by rw [hb]
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, horth, mul_zero,
    real_inner_self_eq_norm_sq] at hinner
  have hnorm_ne : ‖ι v₂‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hιv₂)).ne'
  have hb0 : b = 0 := (mul_eq_zero.mp hinner.symm).resolve_right hnorm_ne
  rw [← hb, hb0, zero_smul]

/-- One-dimensional spans of `H`-orthogonal vectors have strengthened Cauchy–Schwarz cosine
constant `subspaceCosine ι (span {e₁}) (span {v₂}) = 0`. -/
theorem subspaceCosine_span_singleton_eq_zero {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H)
    {e₁ v₂ : V} (horth : ⟪ι e₁, ι v₂⟫_ℝ = 0) :
    subspaceCosine ι (Submodule.span ℝ {e₁}) (Submodule.span ℝ {v₂}) = 0 := by
  refine subspaceCosine_eq_zero_of_ortho fun w₁ hw₁ w₂ hw₂ ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]

end SubspaceIdentities

/-! ### 2. General Counterexample Construction from an Orthogonal Pair -/

section OrthogonalPairCounterexample

private theorem caputoL1Scale_half_inv_sq {Λ₂ : ℝ} (hΛ₂ : 0 < Λ₂) :
    caputoL1Scale (1 / 2 : ℝ) (((Real.Gamma (3 / 2) * (Λ₂ + 1))⁻¹) ^ 2) = (Λ₂ + 1)⁻¹ := by
  have hgamma_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hΛ1_pos : 0 < Λ₂ + 1 := by linarith
  have hr_pos : 0 < (Real.Gamma (3 / 2) * (Λ₂ + 1))⁻¹ := by positivity
  have hdt_pow : (((Real.Gamma (3 / 2) * (Λ₂ + 1))⁻¹) ^ 2) ^ (1 / 2 : ℝ) =
      (Real.Gamma (3 / 2) * (Λ₂ + 1))⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_sq hr_pos.le
  rw [caputoL1Scale_def, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, hdt_pow]
  field_simp [hgamma_pos.ne', hΛ1_pos.ne']

/-- Given any continuous linear pivot map `ι : V →L[ℝ] H` and `H`-orthogonal vectors
`e₁, v₂ : V` with `ι e₁ ≠ 0` and `‖ι v₂‖ = 1`, explicit quadratic potentials `F, G`, time step
`dt = ((Γ(3 / 2) (Λ₂ + 1))⁻¹)²`, and one-step trajectory `u₁ ≡ 0`, `u₂(0) = 0`, `u₂(1) = v₂`
satisfy every hypothesis of Section 3.3 and the un-squared printed condition (with equality
`Λ₂ ≤ Λ₂`), while the total energy strictly increases from `0` to `3 / 2`. -/
theorem partially_explicit_printed_counterexample_of_orthogonal_pair
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H)
    {e₁ v₂ : V} (hιe₁ : ι e₁ ≠ 0) (hιv₂_norm : ‖ι v₂‖ = 1) (horth : ⟪ι e₁, ι v₂⟫_ℝ = 0) :
    let Λ₂ : ℝ := ‖v₂‖ ^ 2
    let μ : ℝ := 2 * (Λ₂ + 2) / Λ₂
    let V₁ : Submodule ℝ V := Submodule.span ℝ {e₁}
    let V₂ : Submodule ℝ V := Submodule.span ℝ {v₂}
    let V_H : Submodule ℝ V := V₁ ⊔ V₂
    let F : V → ℝ := quadraticDiffusionPotential μ
    let g₀ : H := (Λ₂ + 1) • ι v₂
    let G : V → ℝ := quadraticReactionPotential ι 1 g₀
    let dt : ℝ := ((Real.Gamma (3 / 2) * (Λ₂ + 1))⁻¹) ^ 2
    let u₁ : ℕ → V := fun _ ↦ 0
    let u₂ : ℕ → V := fun k ↦ if k = 0 then 0 else v₂
    V₁ ≤ V_H ∧ V₂ ≤ V_H ∧ V₁ ⊔ V₂ = V_H ∧ Disjoint V₁ V₂ ∧
      V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ FiniteDimensional ℝ V₁ ∧ FiniteDimensional ℝ V₂ ∧
      IsDiffusionPotential F (fun _ ↦ μ) (fun _ ↦ μ) ∧
      IsReactionPotential ι G (fun u ↦ (1 : ℝ) • ι u - g₀) (fun _ ↦ 1) 1 1 ∧
      (0 : ℝ) < dt ∧
      IsPartiallyExplicitCaputoScheme ι V₁ V₂ F (fun u ↦ (1 : ℝ) • ι u - g₀) (1 / 2) dt 1 u₁ u₂ ∧
      subspaceCosine ι V₁ V₂ = 0 ∧ subspaceCosine ι V₁ V₂ < 1 ∧
      0 < subspaceCoercivityInf (fun _ ↦ μ) V_H ∧
      BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set V)) ∧
      (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf (fun _ ↦ μ) V_H) *
          subspaceRayleighSup ι V₂ =
        (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale (1 / 2) dt -
          1 * (1 + subspaceCosine ι V₁ V₂) ∧
      (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf (fun _ ↦ μ) V_H) *
          subspaceRayleighSup ι V₂ ≤
        (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale (1 / 2) dt -
          1 * (1 + subspaceCosine ι V₁ V₂) ∧
      F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) = 0 ∧
      F (u₁ 1 + u₂ 1) + G (u₁ 1 + u₂ 1) = 3 / 2 ∧
      F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) < F (u₁ 1 + u₂ 1) + G (u₁ 1 + u₂ 1) := by
  intro Λ₂ μ V₁ V₂ V_H F g₀ G dt u₁ u₂
  have hιv₂_ne : ι v₂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hιv₂_norm
    exact zero_ne_one hιv₂_norm
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ hιe₁ (by rw [h0, map_zero])
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hιv₂_ne (by rw [h0, map_zero])
  have hΛ₂_pos : 0 < Λ₂ := sq_pos_of_pos (norm_pos_iff.mpr hv₂_ne)
  have hμ_pos : 0 < μ := by positivity
  have hV₁_le : V₁ ≤ V_H := le_sup_left
  have hV₂_le : V₂ ≤ V_H := le_sup_right
  have hv₂_mem₂ : v₂ ∈ V₂ := Submodule.subset_span (Set.mem_singleton v₂)
  have hv₂_memH : v₂ ∈ V_H := hV₂_le hv₂_mem₂
  have hdisj : Disjoint V₁ V₂ := disjoint_span_singleton_of_inner_eq_zero hιv₂_ne horth
  have hV₁_ne : V₁ ≠ ⊥ := fun hbot ↦ by
    have hm : e₁ ∈ (⊥ : Submodule ℝ V) := hbot ▸ Submodule.subset_span (Set.mem_singleton e₁)
    exact he₁_ne ((Submodule.mem_bot ℝ).mp hm)
  have hV₂_ne : V₂ ≠ ⊥ := fun hbot ↦ by
    have hm : v₂ ∈ (⊥ : Submodule ℝ V) := hbot ▸ hv₂_mem₂
    exact hv₂_ne ((Submodule.mem_bot ℝ).mp hm)
  have hfd₁ : FiniteDimensional ℝ V₁ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₁)
  have hfd₂ : FiniteDimensional ℝ V₂ := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v₂)
  have hF : IsDiffusionPotential F (fun _ ↦ μ) (fun _ ↦ μ) := by
    simpa only [F, quadraticDiffusionPotential_def] using isDiffusionPotential_quadratic hμ_pos
  have hG : IsReactionPotential ι G (fun u ↦ (1 : ℝ) • ι u - g₀) (fun _ ↦ 1) 1 1 := by
    simpa only [G, quadraticReactionPotential_def] using
      isReactionPotential_quadratic ι 1 g₀ one_pos (by norm_num) one_pos (by norm_num)
  have hgamma_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hdt_pos : 0 < dt := by positivity
  have hscale : caputoL1Scale (1 / 2) dt = (Λ₂ + 1)⁻¹ := caputoL1Scale_half_inv_sq hΛ₂_pos
  have hscheme : IsPartiallyExplicitCaputoScheme ι V₁ V₂ F
      (fun u ↦ (1 : ℝ) • ι u - g₀) (1 / 2) dt 1 u₁ u₂ := by
    rw [isPartiallyExplicitCaputoScheme_def]
    have hstep0 : ∀ (k : ℕ), k < 1 → ∀ w : V,
        ⟪caputoL1Diff (1 / 2) dt (fun j ↦ ι (u₁ j + u₂ j)) k, ι w⟫_ℝ +
          fderiv ℝ F (u₁ (k + 1) + u₂ k) w + ⟪(1 : ℝ) • ι (u₁ k + u₂ k) - g₀, ι w⟫_ℝ = 0 := by
      intro k hk w
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      rw [caputoL1Diff_step_zero (by norm_num : (1 / 2 : ℝ) < 1), hscale, inv_inv]
      have hu1 : u₁ 1 + u₂ 1 = v₂ := by simp [u₁, u₂]
      have hu_mix : u₁ (0 + 1) + u₂ 0 = 0 := by simp [u₁, u₂]
      rw [hu_mix, hu1]
      simp only [map_zero, sub_zero, one_smul, zero_sub, show (Λ₂ + 1) • ι v₂ = g₀ from rfl,
        show fderiv ℝ F 0 w = 0 by simp [F], add_zero, inner_neg_left, add_neg_cancel]
    refine ⟨fun k _ ↦ ⟨?_, ?_⟩, fun k hk v₁ _ ↦ hstep0 k hk v₁, fun k hk w₂ _ ↦ hstep0 k hk w₂⟩
    · simp [u₁]
    · by_cases hk0 : k = 0
      · simp [u₂, hk0]
      · simpa [u₂, hk0] using hv₂_mem₂
  have hcos0 : subspaceCosine ι V₁ V₂ = 0 := subspaceCosine_span_singleton_eq_zero ι horth
  have hcos_lt : subspaceCosine ι V₁ V₂ < 1 := by linarith
  have hc_bar : subspaceCoercivityInf (fun _ ↦ μ) V_H = μ := subspaceCoercivityInf_const μ V_H
  have hc_bar_pos : 0 < subspaceCoercivityInf (fun _ ↦ μ) V_H := by linarith
  have hC_bdd : BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set V)) :=
    bddAbove_crossVariation_quadraticDiffusion hμ_pos hv₂_memH hv₂_mem₂ hv₂_ne
  have hC2_bar : subspaceCrossBound F V_H V₂ = μ :=
    subspaceCrossBound_quadraticDiffusion hμ_pos hv₂_memH hv₂_mem₂ hv₂_ne
  have hray : subspaceRayleighSup ι V₂ = Λ₂ := subspaceRayleighSup_span_singleton hιv₂_norm
  have hcond_eq :
      (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf (fun _ ↦ μ) V_H) *
          subspaceRayleighSup ι V₂ =
        (1 - subspaceCosine ι V₁ V₂) / caputoL1Scale (1 / 2) dt -
          1 * (1 + subspaceCosine ι V₁ V₂) := by
    rw [hC2_bar, hc_bar, hray, hcos0, hscale, div_self hμ_pos.ne', div_inv_eq_mul]
    ring
  have hE0 : F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) = 0 := by
    have hu0 : u₁ 0 + u₂ 0 = 0 := by simp [u₁, u₂]
    rw [hu0]
    simp [F, G]
  have hE1 : F (u₁ 1 + u₂ 1) + G (u₁ 1 + u₂ 1) = 3 / 2 := by
    have hu1 : u₁ 1 + u₂ 1 = v₂ := by simp [u₁, u₂]
    rw [hu1]
    simp only [F, G, quadraticDiffusionPotential_apply, quadraticReactionPotential_apply,
      hιv₂_norm, one_pow, mul_one]
    have hinner_g0 : ⟪g₀, ι v₂⟫_ℝ = Λ₂ + 1 := by
      rw [show g₀ = (Λ₂ + 1) • ι v₂ from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hιv₂_norm, one_pow, mul_one]
    rw [hinner_g0]
    change (μ / 2) * Λ₂ + (1 / 2 - (Λ₂ + 1)) = 3 / 2
    dsimp only [μ]
    field_simp [hΛ₂_pos.ne']
    ring
  have hE_lt : F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) < F (u₁ 1 + u₂ 1) + G (u₁ 1 + u₂ 1) := by
    rw [hE0, hE1]
    norm_num
  exact ⟨hV₁_le, hV₂_le, rfl, hdisj, hV₁_ne, hV₂_ne, hfd₁, hfd₂, hF, hG, hdt_pos, hscheme, hcos0,
    hcos_lt, hc_bar_pos, hC_bdd, hcond_eq, hcond_eq.le, hE0, hE1, hE_lt⟩

end OrthogonalPairCounterexample

/-! ### 3. Concrete Sobolev Witness on `WeightedH10 unitInterval1D (fun _ ↦ 1)` -/

section SobolevCounterexample

/-- Concrete genuine-Sobolev counterexample refuting the un-squared printed Section 3.3
stability condition `(C̄₂ / c̄) * Λ₂ ≤ (1 - γ) / α₀ - B * (1 + γ)` (`paper1.tex`, lines 411–415,
505, 516, 521) on `V = WeightedH10 unitInterval1D (fun _ ↦ 1)`, `H = L²((0, 1))`, and
`ι = weightedValueL unitInterval1D (fun _ ↦ 1)`. All scheme, splitting, coercivity, boundedness,
and printed time-step hypotheses hold jointly (with `γ = 0`, `B = 1`, `α = 1 / 2`, and equality
`Λ₂ ≤ Λ₂`), yet the discrete energy strictly increases (`0 < 3 / 2`) in one step. -/
theorem exists_counterexample_printed_partially_explicit_stability :
    ∃ (V_H V₁ V₂ : Submodule ℝ (WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))))
      (F : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      (c C : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      (G : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      (g : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) →
        Lp ℝ 2 (volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))))
      (b : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      (b_low B α dt : ℝ)
      (u₁ u₂ : ℕ → WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))),
      V₁ ≤ V_H ∧ V₂ ≤ V_H ∧ V₁ ⊔ V₂ = V_H ∧ Disjoint V₁ V₂ ∧
        V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ FiniteDimensional ℝ V₁ ∧ FiniteDimensional ℝ V₂ ∧
        Function.Injective (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) ∧
        IsDiffusionPotential F c C ∧
        IsReactionPotential (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) G g b b_low B ∧
        0 < α ∧ α < 1 ∧ 0 < dt ∧
        IsPartiallyExplicitCaputoScheme
          (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂ F g α dt 1 u₁ u₂ ∧
        subspaceCosine (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂ = 0 ∧
        subspaceCosine (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂ < 1 ∧
        0 < subspaceCoercivityInf c V_H ∧
        BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set _)) ∧
        (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf c V_H) *
            subspaceRayleighSup (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₂ ≤
          (1 - subspaceCosine (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂) /
              caputoL1Scale α dt -
            B * (1 + subspaceCosine (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂) ∧
        F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) = 0 ∧
        F (u₁ 1 + u₂ 1) + G (u₁ 1 + u₂ 1) = 3 / 2 ∧
        F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) < F (u₁ 1 + u₂ 1) + G (u₁ 1 + u₂ 1) := by
  obtain ⟨u₁s, u₂s, _, _, _, _, hu₁s_val, hu₂s_val, _, _, _, _, _, _, _, _, _, _, horth_s⟩ :=
    exists_disjoint_support_w1p0_unitInterval1D
  let ι := weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))
  let e₁ : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) := WeightedH10.ofW1p0 u₁s
  let e₂ : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) := WeightedH10.ofW1p0 u₂s
  have hι_eq₁ : ι e₁ = TauCeti.W1p0.valueL u₁s :=
    (weightedValueL_apply unitInterval1D (fun _ ↦ (1 : ℝ)) e₁).trans
      (TauCeti.W1p0.valueL_apply u₁s).symm
  have hι_eq₂ : ι e₂ = TauCeti.W1p0.valueL u₂s :=
    (weightedValueL_apply unitInterval1D (fun _ ↦ (1 : ℝ)) e₂).trans
      (TauCeti.W1p0.valueL_apply u₂s).symm
  have hιe₁ : ι e₁ ≠ 0 := hι_eq₁.symm ▸ hu₁s_val
  have hιe₂ : ι e₂ ≠ 0 := hι_eq₂.symm ▸ hu₂s_val
  have hιe₂_pos : 0 < ‖ι e₂‖ := norm_pos_iff.mpr hιe₂
  let v₂ : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) := ‖ι e₂‖⁻¹ • e₂
  have hιv₂_norm : ‖ι v₂‖ = 1 := by
    rw [show ι v₂ = ‖ι e₂‖⁻¹ • ι e₂ from map_smul ι ‖ι e₂‖⁻¹ e₂, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hιe₂_pos), inv_mul_cancel₀ hιe₂_pos.ne']
  have horth : ⟪ι e₁, ι v₂⟫_ℝ = 0 := by
    rw [show ι v₂ = ‖ι e₂‖⁻¹ • ι e₂ from map_smul ι ‖ι e₂‖⁻¹ e₂, real_inner_smul_right,
      hι_eq₁, hι_eq₂]
    exact mul_eq_zero_of_right _ horth_s
  have hι_inj : Function.Injective ι := weightedValueL_injective unitInterval1D (fun _ ↦ (1 : ℝ))
  let Λ₂ : ℝ := ‖v₂‖ ^ 2
  let μ : ℝ := 2 * (Λ₂ + 2) / Λ₂
  let V₁ : Submodule ℝ (WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))) := Submodule.span ℝ {e₁}
  let V₂ : Submodule ℝ (WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))) := Submodule.span ℝ {v₂}
  let V_H : Submodule ℝ (WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))) := V₁ ⊔ V₂
  let F := quadraticDiffusionPotential (V := WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))) μ
  let g₀ := (Λ₂ + 1) • ι v₂
  let G := quadraticReactionPotential ι 1 g₀
  let dt : ℝ := ((Real.Gamma (3 / 2) * (Λ₂ + 1))⁻¹) ^ 2
  let u₁ : ℕ → WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) := fun _ ↦ 0
  let u₂ : ℕ → WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) := fun k ↦ if k = 0 then 0 else v₂
  obtain ⟨hV₁, hV₂, hsup, hdisj, hV₁_ne, hV₂_ne, hfd₁, hfd₂, hF, hG, hdt_pos, hscheme, hcos0,
      hcos_lt, hc_pos, hC_bdd, _, hcond_le, hE0, hE1, hE_lt⟩ :=
    partially_explicit_printed_counterexample_of_orthogonal_pair ι hιe₁ hιv₂_norm horth
  exact ⟨V_H, V₁, V₂, F, (fun _ ↦ μ), (fun _ ↦ μ), G, (fun u ↦ (1 : ℝ) • ι u - g₀),
    (fun _ ↦ 1), 1, 1, 1 / 2, dt, u₁, u₂, hV₁, hV₂, hsup, hdisj, hV₁_ne, hV₂_ne,
    hfd₁, hfd₂, hι_inj, hF, hG, by norm_num, by norm_num, hdt_pos, hscheme, hcos0, hcos_lt,
    hc_pos, hC_bdd, hcond_le, hE0, hE1, hE_lt⟩

/-- Formal refutation of the universally quantified Section 3.3 printed stability statement on
`WeightedH10 unitInterval1D (fun _ ↦ 1)`: even under full finite-dimensional direct-sum splitting
hypotheses (`V₁ ⊔ V₂ = V_H`, `Disjoint V₁ V₂`, `V₁ ≠ ⊥`, `V₂ ≠ ⊥`), the un-squared printed
inequality `(C̄₂ / c̄) * Λ₂ ≤ (1 - γ) / α₀ - B * (1 + γ)` does not imply energy non-increase. -/
theorem not_forall_partially_explicit_energy_stability_printed :
    ¬ ∀ (V_H V₁ V₂ : Submodule ℝ (WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ))))
      (_ : V₁ ≤ V_H) (_ : V₂ ≤ V_H) (_ : V₁ ⊔ V₂ = V_H) (_ : Disjoint V₁ V₂)
      (_ : V₁ ≠ ⊥) (_ : V₂ ≠ ⊥) [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
      (F : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      (c C : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      [IsDiffusionPotential F c C]
      (G : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ)
      (g : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) →
        Lp ℝ 2 (volume.restrict (unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)))))
      (b : WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)) → ℝ) (b_low B : ℝ)
      [IsReactionPotential (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) G g b b_low B]
      (α dt : ℝ) (_ : 0 < α) (_ : α < 1) (_ : 0 < dt)
      (K : ℕ) (u₁ u₂ : ℕ → WeightedH10 unitInterval1D (fun _ ↦ (1 : ℝ)))
      (_ : IsPartiallyExplicitCaputoScheme
        (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂ F g α dt K u₁ u₂)
      (N : ℕ) (_ : N < K)
      (_ : 0 < subspaceCoercivityInf c V_H)
      (_ : BddAbove ((crossVariationConst F V_H V₂) '' (V_H : Set _)))
      (_ : (subspaceCrossBound F V_H V₂ / subspaceCoercivityInf c V_H) *
          subspaceRayleighSup (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₂ ≤
        (1 - subspaceCosine (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂) /
            caputoL1Scale α dt -
          B * (1 + subspaceCosine (weightedValueL unitInterval1D (fun _ ↦ (1 : ℝ))) V₁ V₂)),
      F (u₁ (N + 1) + u₂ (N + 1)) + G (u₁ (N + 1) + u₂ (N + 1)) ≤
        F (u₁ 0 + u₂ 0) + G (u₁ 0 + u₂ 0) := by
  intro hfor
  obtain ⟨V_H, V₁, V₂, F, c, C, G, g, b, b_low, B, α, dt, u₁, u₂,
      hV₁, hV₂, hsup, hdisj, hV₁_ne, hV₂_ne, hfd₁, hfd₂, _, hF, hG, hα0, hα1, hdt, hscheme,
      _, _, hc_pos, hC_bdd, hcond, _, _, hE_lt⟩ :=
    exists_counterexample_printed_partially_explicit_stability
  have hle := @hfor V_H V₁ V₂ hV₁ hV₂ hsup hdisj hV₁_ne hV₂_ne hfd₁ hfd₂
    F c C hF G g b b_low B hG α dt hα0 hα1 hdt 1 u₁ u₂ hscheme 0 Nat.zero_lt_one
    hc_pos hC_bdd hcond
  exact hE_lt.not_ge hle

end SobolevCounterexample

end Papers.arxiv_2110_13248
