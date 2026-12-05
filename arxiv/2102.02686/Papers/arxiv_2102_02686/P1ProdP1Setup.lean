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

public import Papers.arxiv_2102_02686.SurfaceVSITExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Setup and Worst Cocharacters for $\mathbb{P}^1 \times \mathbb{P}^1$ (§§6.1–6.4)

Formalization under standard Lean axioms of the fan $\Sigma_{\mathrm{ex}}$ for
$\mathbb{P}^1_{\mathbb{C}} \times \mathbb{P}^1_{\mathbb{C}}$, its divisor class and Picard
bases, generic and reduced ample cones, cocharacter space, primitive collections, orthogonal
projections, worst one-parameter subgroups, and the absence of type-one walls from Sections
6.1–6.4 (`main.tex` lines 1783–2056) of Chi-yu Cheng, *Variation of Stratifications From Toric
GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Fan setup & Picard basis (§§6.1–6.2)**: `p1ProdP1Fan`, `p1ProdP1Ray`,
  `p1ProdP1Fan_maximal_cones_iff`, `p1ProdP1_classGroup_relations`, `p1ProdP1_cDiv_basis`,
  `p1ProdP1Divisor`, `p1ProdP1GenDivisor`, `mem_ampleCone_p1ProdP1Divisor_iff`,
  `mem_ampleCone_p1ProdP1GenDivisor_iff`.
- **Cocharacters, primitive collections, & projections (§6.3)**: `p1ProdP1_coxGroup_mem_range_iff`,
  `p1ProdP1_oneParam_mem_range_iff`, `p1ProdP1OneParamVec`, `p1ProdP1_isPrimitiveCollection_iff`,
  `p1ProdP1_unstableStateFinset_iff`, `p1ProdP1VecEmpty`, `p1ProdP1Vec01`, `p1ProdP1Vec23`,
  `p1ProdP1Gen_proj_empty`, `p1ProdP1Gen_proj_01`, `p1ProdP1Gen_proj_23`, `p1ProdP1_proj_empty`,
  `p1ProdP1_proj_01`, `p1ProdP1_proj_23`, `p1ProdP1_worstCochar_empty`,
  `p1ProdP1_worstCochar_01`, `p1ProdP1_worstCochar_23`.
- **Type-one wall absence (§6.4)**: `not_isTypeOneWall_p1ProdP1Fan`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`), §§6.1–6.4 (lines
1783–2056).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Matrix Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

section P1ProdP1Setup

/-! ### 1. Fan Setup, Ray Numbering, and Maximal Cones (§6.1) -/

/-- The smooth complete fan `Σ_ex` of `ℙ¹ × ℙ¹` (`main.tex` lines 1783–1801). -/
noncomputable abbrev p1ProdP1Fan : Fan (intCastVec (d := 2)) :=
  planarCyclicFan isCyclicPlanarFanRays_p1ProdP1

/-- `p1ProdP1Fan` is complete. -/
theorem isComplete_p1ProdP1Fan : p1ProdP1Fan.IsComplete :=
  isComplete_planarCyclicFan isCyclicPlanarFanRays_p1ProdP1

/-- `p1ProdP1Fan` is simplicial. -/
theorem isSimplicial_p1ProdP1Fan : p1ProdP1Fan.IsSimplicial :=
  isSimplicial_planarCyclicFan isCyclicPlanarFanRays_p1ProdP1

/-- `p1ProdP1Fan` is regular (smooth). -/
theorem isRegular_p1ProdP1Fan : p1ProdP1Fan.IsRegular :=
  isRegular_planarCyclicFan_p1ProdP1

/-- `p1ProdP1Fan` is a projective toric fan. -/
theorem isProjectiveToricFan_p1ProdP1Fan : IsProjectiveToricFan p1ProdP1Fan :=
  isProjectiveToricFan_p1ProdP1

/-- Ray indexing `Fin 4 ≃ p1ProdP1Fan.Ray` matching `main.tex` lines 1785–1789:
`u₀ = (1, 0), u₁ = (-1, 0), u₂ = (0, 1), u₃ = (0, -1)`. -/
@[expose] noncomputable def p1ProdP1Ray : Fin 4 ≃ p1ProdP1Fan.Ray :=
  (Equiv.swap (1 : Fin 4) 2).trans (planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1)

@[simp]
theorem p1ProdP1Fan_rayGenerator_p1ProdP1Ray (k : Fin 4) :
    p1ProdP1Fan.rayGenerator (p1ProdP1Ray k) = ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]] k := by
  change (planarCyclicFan isCyclicPlanarFanRays_p1ProdP1).rayGenerator
    (planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1 (Equiv.swap (1 : Fin 4) 2 k)) = _
  rw [rayGenerator_planarCyclicFanRayEquiv]; fin_cases k <;> rfl

/-- Correspondence between `p1ProdP1Ray` and the cyclic ray indexing `planarCyclicFanRayEquiv`. -/
theorem p1ProdP1Ray_eq_cyclic (k : Fin 4) :
    p1ProdP1Ray k = planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1
      (Equiv.swap (1 : Fin 4) 2 k) := rfl

private theorem planarTwoRayCone_symm (u v : Fin 2 → ℝ) :
    planarTwoRayCone u v = planarTwoRayCone v u := by
  rw [planarTwoRayCone_def, planarTwoRayCone_def, Set.pair_comm]

/-- Maximal cones of `p1ProdP1Fan` are `Cone(u₀, u₂), Cone(u₁, u₂), Cone(u₁, u₃), Cone(u₀, u₃)`
(`main.tex` lines 1791–1796). -/
theorem p1ProdP1Fan_maximal_cones_iff (σ : PointedCone ℝ (Fin 2 → ℝ)) :
    Maximal (· ∈ p1ProdP1Fan.cones) σ ↔
      σ = planarTwoRayCone (intCastVec ![1, 0]) (intCastVec ![0, 1]) ∨
      σ = planarTwoRayCone (intCastVec ![-1, 0]) (intCastVec ![0, 1]) ∨
      σ = planarTwoRayCone (intCastVec ![-1, 0]) (intCastVec ![0, -1]) ∨
      σ = planarTwoRayCone (intCastVec ![1, 0]) (intCastVec ![0, -1]) := by
  rw [planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_p1ProdP1]
  have hm1 : planarCyclicMaxCone p1ProdP1Rays 1 =
      planarTwoRayCone (intCastVec ![-1, 0]) (intCastVec ![0, 1]) := by
    rw [planarCyclicMaxCone_def, cyclicNext_fin4_one, p1ProdP1Rays_one, p1ProdP1Rays_two,
      planarTwoRayCone_symm]
  have hm3 : planarCyclicMaxCone p1ProdP1Rays 3 =
      planarTwoRayCone (intCastVec ![1, 0]) (intCastVec ![0, -1]) := by
    rw [planarCyclicMaxCone_def, cyclicNext_fin4_three, p1ProdP1Rays_three, p1ProdP1Rays_zero,
      planarTwoRayCone_symm]
  constructor
  · rintro ⟨k, rfl⟩; fin_cases k <;> dsimp only
    exacts [Or.inl rfl, Or.inr (Or.inl hm1), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr hm3))]
  · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, hm1.symm⟩, ⟨2, rfl⟩, ⟨3, hm3.symm⟩]

/-! ### 2. Picard Group Basis and Ample Cone (§6.2, lines 1890 & 1936–1937) -/

/-- Membership of the reference maximal cone `σ₀ = Cone(u₁, u₃) = Cone((-1, 0), (0, -1))` in
`p1ProdP1Fan.cones`. -/
theorem p1ProdP1_sigma0_mem :
    planarCyclicMaxCone p1ProdP1Rays 2 ∈ p1ProdP1Fan.cones :=
  planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_p1ProdP1 2

/-- The reference maximal cone `σ₀ = Cone((-1, 0), (0, -1))` spans `ℝ²`. -/
theorem p1ProdP1_sigma0_span :
    Submodule.span ℝ (planarCyclicMaxCone p1ProdP1Rays 2 : Set (Fin 2 → ℝ)) = ⊤ :=
  isComplete_span_eq_top_of_maximal isComplete_p1ProdP1Fan <|
    (planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_p1ProdP1).mpr ⟨2, rfl⟩

private theorem p1ProdP1_ray_le_sigma0_iff (k : Fin 4) :
    (p1ProdP1Ray k).toCone.1 ≤ planarCyclicMaxCone p1ProdP1Rays 2 ↔ k = 1 ∨ k = 3 := by
  rw [p1ProdP1Ray_eq_cyclic,
    planarCyclicFan_ray_le_maxCone_iff_fin4 isCyclicPlanarFanRays_p1ProdP1 _ 2,
    cyclicNext_fin4_two]
  fin_cases k <;> decide

/-- Ray generator relations `u₀ + u₁ = 0` and `u₂ + u₃ = 0` (`main.tex` line 1937). -/
theorem p1ProdP1_ray_relations :
    p1ProdP1Fan.rayGenerator (p1ProdP1Ray 0) + p1ProdP1Fan.rayGenerator (p1ProdP1Ray 1) = 0 ∧
    p1ProdP1Fan.rayGenerator (p1ProdP1Ray 2) + p1ProdP1Fan.rayGenerator (p1ProdP1Ray 3) = 0 := by
  simp

/-- Divisor class relations `[D₀] = [D₁]` and `[D₂] = [D₃]` in `Cl(ℙ¹ × ℙ¹)` (§6.2). -/
theorem p1ProdP1_classGroup_relations :
    p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor (p1ProdP1Ray 0)) =
      p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor (p1ProdP1Ray 1)) ∧
    p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor (p1ProdP1Ray 2)) =
      p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor (p1ProdP1Ray 3)) := by
  have hrel (r₀ r₁ : p1ProdP1Fan.Ray) (c : Fin 2)
      (h : ∀ k : Fin 4, p1ProdP1Fan.primeDivisor r₀ (p1ProdP1Ray k) -
        p1ProdP1Fan.primeDivisor r₁ (p1ProdP1Ray k) = p1ProdP1Fan.rayGenerator (p1ProdP1Ray k) c) :
      p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor r₀) =
        p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor r₁) := by
    have hd : p1ProdP1Fan.primeDivisor r₀ - p1ProdP1Fan.primeDivisor r₁ =
        p1ProdP1Fan.principalDivisorHom
          (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) c).toAddMonoidHom := by
      ext ρ; obtain ⟨k, rfl⟩ := p1ProdP1Ray.surjective ρ
      simpa [p1ProdP1Fan.principalDivisorHom_apply] using h k
    have hc := congrArg p1ProdP1Fan.toToricClassGroup hd
    rwa [map_sub, p1ProdP1Fan.toToricClassGroup_principalDivisorHom, sub_eq_zero] at hc
  exact ⟨hrel _ _ 0 fun k ↦ by fin_cases k <;> simp [Fan.primeDivisor_def,
      p1ProdP1Ray.injective.eq_iff],
    hrel _ _ 1 fun k ↦ by fin_cases k <;> simp [Fan.primeDivisor_def,
      p1ProdP1Ray.injective.eq_iff]⟩

/-- Picard group relations `picardPrimeDivisor [D₀] = [D₁]` and `[D₂] = [D₃]`. -/
theorem p1ProdP1_picard_relations :
    picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 0) =
      picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 1) ∧
    picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 2) =
      picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 3) := by
  refine ⟨p1ProdP1Fan.picardToClassGroupHom_injective ?_,
      p1ProdP1Fan.picardToClassGroupHom_injective ?_⟩
  · simpa only [picardToClassGroupHom_picardPrimeDivisorOfIsRegular] using
      p1ProdP1_classGroup_relations.1
  · simpa only [picardToClassGroupHom_picardPrimeDivisorOfIsRegular] using
      p1ProdP1_classGroup_relations.2

private noncomputable def p1ProdP1OffConeEquiv :
    Fin 2 ≃ {ρ : p1ProdP1Fan.Ray // ¬ ρ.toCone.1 ≤ planarCyclicMaxCone p1ProdP1Rays 2} where
  toFun i := ⟨p1ProdP1Ray (if i = 0 then 0 else 2), by
    rw [p1ProdP1_ray_le_sigma0_iff]; fin_cases i <;> decide⟩
  invFun ρ := if p1ProdP1Ray.symm ρ.1 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp [Equiv.symm_apply_apply]
  right_inv ρ := by
    have hk := ρ.2; rw [← p1ProdP1Ray.apply_symm_apply ρ.1, p1ProdP1_ray_le_sigma0_iff] at hk
    generalize heq : p1ProdP1Ray.symm ρ.1 = k at hk ⊢
    have hρ : p1ProdP1Ray k = ρ.1 := heq ▸ p1ProdP1Ray.apply_symm_apply ρ.1
    apply Subtype.ext; dsimp only; fin_cases k
    · simpa [heq] using hρ
    · exact absurd (Or.inl rfl) hk
    · simpa [heq] using hρ
    · exact absurd (Or.inr rfl) hk

/-- Explicit `ℤ`-basis `{[D₀], [D₂]}` of `Cl(ℙ¹ × ℙ¹) ≃ Pic(ℙ¹ × ℙ¹)` off
`σ₀ = Cone((-1, 0), (0, -1))` (§6.2, `main.tex` line 1890). -/
theorem p1ProdP1_cDiv_basis :
    Function.Bijective p1ProdP1Fan.picardToClassGroupHom ∧
      Module.Free ℤ p1ProdP1Fan.ToricPicardGroup ∧
      Module.Free ℤ p1ProdP1Fan.ToricClassGroup ∧
      ∃ b : Module.Basis (Fin 2) ℤ p1ProdP1Fan.ToricClassGroup,
        b 0 = p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor (p1ProdP1Ray 0)) ∧
        b 1 = p1ProdP1Fan.toToricClassGroup (p1ProdP1Fan.primeDivisor (p1ProdP1Ray 2)) := by
  have hc := cDiv_basis_isRegular isRegular_p1ProdP1Fan p1ProdP1_sigma0_mem p1ProdP1_sigma0_span
  let b := (classGroupBasisOfIsRegular isRegular_p1ProdP1Fan p1ProdP1_sigma0_mem
    p1ProdP1_sigma0_span).reindex p1ProdP1OffConeEquiv.symm
  exact ⟨hc.1, hc.2.1, hc.2.2.1, b, by simp [b, hc.2.2.2.2, p1ProdP1OffConeEquiv],
    by simp [b, hc.2.2.2.2, p1ProdP1OffConeEquiv]⟩

/-- Reduced Picard-basis divisor `D = a₀ D₀ + a₂ D₂ ∈ Pic(ℙ¹ × ℙ¹)_ℝ` (§6.2, line 1890). -/
@[expose] noncomputable def p1ProdP1Divisor (a₀ a₂ : ℝ) : PicardReal p1ProdP1Fan :=
  a₀ • picardToReal p1ProdP1Fan
      (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 0)) +
  a₂ • picardToReal p1ProdP1Fan
      (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 2))

/-- Definitional unfolding of `p1ProdP1Divisor`. -/
theorem p1ProdP1Divisor_def (a₀ a₂ : ℝ) :
    p1ProdP1Divisor a₀ a₂ =
      a₀ • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 0)) +
      a₂ • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 2)) := rfl

private theorem p1ProdP1_picardOffConeRealMap_divisor (a₀ a₂ : ℝ) :
    ∀ i : Fin 2,
      picardOffConeRealMap p1ProdP1Fan p1ProdP1_sigma0_mem p1ProdP1_sigma0_span
          (p1ProdP1Divisor a₀ a₂) (p1ProdP1OffConeEquiv i) =
        if i = 0 then a₀ else a₂ := by
  classical
  have hmap (k : Fin 2) :=
    picardOffConeMap_picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan p1ProdP1_sigma0_mem
      p1ProdP1_sigma0_span (p1ProdP1OffConeEquiv k)
  intro i; simp only [p1ProdP1Divisor, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, picardToReal_apply, picardOffConeRealMap_tmul, one_mul]
  change a₀ * (picardOffConeMap p1ProdP1Fan p1ProdP1_sigma0_mem p1ProdP1_sigma0_span
      (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1OffConeEquiv 0).1)
      (p1ProdP1OffConeEquiv i) : ℝ) +
    a₂ * (picardOffConeMap p1ProdP1Fan p1ProdP1_sigma0_mem p1ProdP1_sigma0_span
      (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1OffConeEquiv 1).1)
      (p1ProdP1OffConeEquiv i) : ℝ) = _
  rw [hmap 0, hmap 1]; fin_cases i <;> simp [p1ProdP1OffConeEquiv.injective.eq_iff]

/-- Injectivity of the basis parametrization `p1ProdP1Divisor`. -/
theorem p1ProdP1Divisor_inj {a₀ a₂ b₀ b₂ : ℝ}
    (h : p1ProdP1Divisor a₀ a₂ = p1ProdP1Divisor b₀ b₂) : a₀ = b₀ ∧ a₂ = b₂ := by
  have h0 := p1ProdP1_picardOffConeRealMap_divisor a₀ a₂ 0
  have h1 := p1ProdP1_picardOffConeRealMap_divisor a₀ a₂ 1
  rw [h, p1ProdP1_picardOffConeRealMap_divisor] at h0 h1
  exact ⟨Eq.symm (by simpa using h0), Eq.symm (by simpa using h1)⟩

/-- Every `D ∈ Pic(ℙ¹ × ℙ¹)_ℝ` is uniquely of the form `p1ProdP1Divisor a₀ a₂`. -/
theorem exists_unique_p1ProdP1Divisor (D : PicardReal p1ProdP1Fan) :
    ∃! p : ℝ × ℝ, D = p1ProdP1Divisor p.1 p.2 := by
  let f := picardOffConeRealMap p1ProdP1Fan p1ProdP1_sigma0_mem p1ProdP1_sigma0_span D
  refine ⟨(f (p1ProdP1OffConeEquiv 0), f (p1ProdP1OffConeEquiv 1)), ?_, fun ⟨b₀, b₂⟩ hb ↦ ?_⟩
  · apply picardOffConeRealMap_injective p1ProdP1Fan p1ProdP1_sigma0_mem p1ProdP1_sigma0_span
    ext ν; obtain ⟨i, rfl⟩ := p1ProdP1OffConeEquiv.surjective ν
    rw [p1ProdP1_picardOffConeRealMap_divisor]; fin_cases i <;> rfl
  · have h0 := p1ProdP1_picardOffConeRealMap_divisor b₀ b₂ 0
    have h1 := p1ProdP1_picardOffConeRealMap_divisor b₀ b₂ 1
    rw [← hb] at h0 h1; exact Prod.ext h0.symm h1.symm

/-- General divisor `∑_{i=0}^3 aᵢ Dᵢ ∈ Pic(ℙ¹ × ℙ¹)_ℝ`, equal to
`p1ProdP1Divisor (a₀ + a₁) (a₂ + a₃)` (§6.2, line 1937). -/
@[expose] noncomputable def p1ProdP1GenDivisor (a₀ a₁ a₂ a₃ : ℝ) : PicardReal p1ProdP1Fan :=
  p1ProdP1Divisor (a₀ + a₁) (a₂ + a₃)

/-- Definitional unfolding of `p1ProdP1GenDivisor`. -/
theorem p1ProdP1GenDivisor_def (a₀ a₁ a₂ a₃ : ℝ) :
    p1ProdP1GenDivisor a₀ a₁ a₂ a₃ = p1ProdP1Divisor (a₀ + a₁) (a₂ + a₃) := rfl

/-- `p1ProdP1GenDivisor a₀ a₁ a₂ a₃` equals `∑ i, aᵢ Dᵢ` in `Pic(ℙ¹ × ℙ¹)_ℝ`. -/
theorem p1ProdP1GenDivisor_eq_sum (a₀ a₁ a₂ a₃ : ℝ) :
    p1ProdP1GenDivisor a₀ a₁ a₂ a₃ =
      a₀ • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 0)) +
      a₁ • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 1)) +
      a₂ • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 2)) +
      a₃ • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 3)) := by
  rw [p1ProdP1GenDivisor, p1ProdP1Divisor, ← p1ProdP1_picard_relations.1,
    ← p1ProdP1_picard_relations.2, add_smul, add_smul]; abel

/-- **Reduced ample cone of `ℙ¹ × ℙ¹`** (`L_red = [(1, 0), (0, 1)]`, §6.2 line 1937):
`a₀ D₀ + a₂ D₂ ∈ ampleCone` iff `0 < a₀ ∧ 0 < a₂`. -/
theorem mem_ampleCone_p1ProdP1Divisor_iff (a₀ a₂ : ℝ) :
    p1ProdP1Divisor a₀ a₂ ∈ ampleCone p1ProdP1Fan ↔ 0 < a₀ ∧ 0 < a₂ := by
  have h0 : p1ProdP1Ray 0 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1 0 := rfl
  have h2 : p1ProdP1Ray 2 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1 1 := rfl
  rw [p1ProdP1Divisor, h0, h2]; exact mem_ampleCone_p1ProdP1_iff a₀ a₂

/-- **Generic ample cone of `ℙ¹ × ℙ¹`** (`L_gen = [(1, 1, 0, 0), (0, 0, 1, 1)]`, §6.2 line
1937): `∑ aᵢ Dᵢ ∈ ampleCone` iff `0 < a₀ + a₁ ∧ 0 < a₂ + a₃`. -/
theorem mem_ampleCone_p1ProdP1GenDivisor_iff (a₀ a₁ a₂ a₃ : ℝ) :
    p1ProdP1GenDivisor a₀ a₁ a₂ a₃ ∈ ampleCone p1ProdP1Fan ↔ 0 < a₀ + a₁ ∧ 0 < a₂ + a₃ :=
  mem_ampleCone_p1ProdP1Divisor_iff (a₀ + a₁) (a₂ + a₃)

/-! ### 3. Cocharacter Space, Primitive Collections, and Potential 1-PS Vectors (§6.3) -/

/-- Explicit torus embedding `G ≃ (ℂˣ)² ↪ (ℂˣ)⁴`, `(t₁, t₂) ↦ (t₁, t₁, t₂, t₂)` (§6.3). -/
theorem p1ProdP1_coxGroup_mem_range_iff (t : p1ProdP1Fan.Ray → ℂˣ) :
    t ∈ Set.range (coxGroupToTorus p1ProdP1Fan) ↔
      ∃ t₁ t₂ : ℂˣ, ∀ k : Fin 4, t (p1ProdP1Ray k) = ![t₁, t₁, t₂, t₂] k := by
  let _ := Fintype.ofFinite p1ProdP1Fan.Ray; rw [mem_range_coxGroupToTorus_iff]
  have hprod (m : (Fin 2 → ℤ) →+ ℤ) :
      (∏ ρ : p1ProdP1Fan.Ray, t ρ ^ m (p1ProdP1Fan.rayGenerator ρ)) =
        t (p1ProdP1Ray 0) ^ m ![1, 0] * t (p1ProdP1Ray 1) ^ m ![-1, 0] *
          t (p1ProdP1Ray 2) ^ m ![0, 1] * t (p1ProdP1Ray 3) ^ m ![0, -1] := by
    rw [← p1ProdP1Ray.prod_comp (g := fun ρ ↦ t ρ ^ m (p1ProdP1Fan.rayGenerator ρ))]
    simp [Fin.prod_univ_four, mul_assoc]
  constructor
  · intro hm
    have hm0 := hm (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0).toAddMonoidHom
    have hm1 := hm (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1).toAddMonoidHom
    rw [hprod] at hm0 hm1; norm_num at hm0 hm1
    have ht1 : t (p1ProdP1Ray 1) = t (p1ProdP1Ray 0) :=
      (mul_inv_eq_one.mp (by simpa using hm0)).symm
    have ht3 : t (p1ProdP1Ray 3) = t (p1ProdP1Ray 2) :=
      (mul_inv_eq_one.mp (by simpa using hm1)).symm
    exact ⟨t (p1ProdP1Ray 0), t (p1ProdP1Ray 2), fun k ↦ by fin_cases k <;> simp [ht1, ht3]⟩
  · rintro ⟨t₁, t₂, ht⟩ m; rw [hprod, ht 0, ht 1, ht 2, ht 3]
    have hn1 : (![-1, 0] : Fin 2 → ℤ) = -![1, 0] := by ext i; fin_cases i <;> rfl
    have hn2 : (![0, -1] : Fin 2 → ℤ) = -![0, 1] := by ext i; fin_cases i <;> rfl
    change t₁ ^ m ![1, 0] * t₁ ^ m ![-1, 0] * t₂ ^ m ![0, 1] * t₂ ^ m ![0, -1] = 1
    rw [hn1, hn2, map_neg, map_neg, zpow_neg, zpow_neg, mul_inv_cancel, one_mul, mul_inv_cancel]

/-- Explicit lattice embedding `Γ(G) ≃ ℤ² ↪ ℤ⁴`, `(a, b) ↦ (a, a, b, b)` (§6.3). -/
theorem p1ProdP1_oneParam_mem_range_iff (b : p1ProdP1Fan.Ray →₀ ℤ) :
    b ∈ Set.range (oneParamToRayDivisor p1ProdP1Fan) ↔
      ∃ a b' : ℤ, ∀ k : Fin 4, b (p1ProdP1Ray k) = ![a, a, b', b'] k := by
  let _ := Fintype.ofFinite p1ProdP1Fan.Ray
  rw [mem_range_oneParamToRayDivisor_iff, rayRelationMap_apply_fintype,
    ← p1ProdP1Ray.sum_comp (g := fun ρ ↦ b ρ • p1ProdP1Fan.rayGenerator ρ)]
  simp only [Fin.sum_univ_four, p1ProdP1Fan_rayGenerator_p1ProdP1Ray]
  constructor
  · intro h0; have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; simp at hc0 hc1
    exact ⟨b (p1ProdP1Ray 0), b (p1ProdP1Ray 2), fun k ↦ by fin_cases k <;> simp <;> omega⟩
  · rintro ⟨a, b', hb⟩; ext j; fin_cases j <;> simp [hb 0, hb 1, hb 2, hb 3]

/-- Explicit element `(a, b) ↦ (a, a, b, b)` of `OneParamEuclidean p1ProdP1Fan` (§6.3). -/
noncomputable def p1ProdP1OneParamVec (a b : ℝ) : OneParamEuclidean p1ProdP1Fan :=
  ⟨WithLp.toLp 2 (fun ρ ↦ ![a, a, b, b] (p1ProdP1Ray.symm ρ)), by
    let _ := Fintype.ofFinite p1ProdP1Fan.Ray
    rw [mem_oneParamEuclideanSubmodule_iff, rayRelationReal_eq_zero_iff_sum]
    intro k; rw [← p1ProdP1Ray.sum_comp]; fin_cases k <;> simp [Fin.sum_univ_four]⟩

@[simp, grind =]
theorem p1ProdP1OneParamVec_zero (a b : ℝ) :
    (p1ProdP1OneParamVec a b).1.ofLp (p1ProdP1Ray 0) = a := by simp [p1ProdP1OneParamVec]

@[simp, grind =]
theorem p1ProdP1OneParamVec_one (a b : ℝ) :
    (p1ProdP1OneParamVec a b).1.ofLp (p1ProdP1Ray 1) = a := by simp [p1ProdP1OneParamVec]

@[simp, grind =]
theorem p1ProdP1OneParamVec_two (a b : ℝ) :
    (p1ProdP1OneParamVec a b).1.ofLp (p1ProdP1Ray 2) = b := by simp [p1ProdP1OneParamVec]

@[simp, grind =]
theorem p1ProdP1OneParamVec_three (a b : ℝ) :
    (p1ProdP1OneParamVec a b).1.ofLp (p1ProdP1Ray 3) = b := by simp [p1ProdP1OneParamVec]

/-- Coordinate evaluation of `p1ProdP1OneParamVec`. -/
theorem p1ProdP1OneParamVec_apply (a b : ℝ) (k : Fin 4) :
    (p1ProdP1OneParamVec a b).1.ofLp (p1ProdP1Ray k) = ![a, a, b, b] k := by
  simp [p1ProdP1OneParamVec]

/-- Every element of `OneParamEuclidean p1ProdP1Fan` is uniquely `p1ProdP1OneParamVec a b`. -/
theorem exists_unique_p1ProdP1OneParamVec (v : OneParamEuclidean p1ProdP1Fan) :
    ∃! p : ℝ × ℝ, v = p1ProdP1OneParamVec p.1 p.2 := by
  let _ := Fintype.ofFinite p1ProdP1Fan.Ray
  have hrel := (rayRelationReal_eq_zero_iff_sum p1ProdP1Fan _).mp
    ((mem_oneParamEuclideanSubmodule_iff p1ProdP1Fan _).mp v.2)
  have h0 := hrel 0; have h1 := hrel 1; rw [← p1ProdP1Ray.sum_comp] at h0 h1
  simp only [Fin.sum_univ_four, Finsupp.equivFunOnFinite_symm_apply_apply,
    p1ProdP1Fan_rayGenerator_p1ProdP1Ray] at h0 h1
  norm_num at h0 h1
  refine ⟨(v.1.ofLp (p1ProdP1Ray 0), v.1.ofLp (p1ProdP1Ray 2)),
    oneParamEuclidean_ext fun ρ ↦ ?_, fun ⟨a, b⟩ h ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := p1ProdP1Ray.surjective ρ; fin_cases k <;> simp <;> linarith
  · have h' := congrArg (fun w : OneParamEuclidean p1ProdP1Fan ↦
        (w.1.ofLp (p1ProdP1Ray 0), w.1.ofLp (p1ProdP1Ray 2))) h
    simpa using h'.symm

/-- Inner product formula `⟪(a, b), (c, d)⟫ = 2ac + 2bd` on `Γ(G)_ℝ` for `ℙ¹ × ℙ¹`. -/
theorem p1ProdP1OneParamVec_inner (a b c d : ℝ) :
    ⟪p1ProdP1OneParamVec a b, p1ProdP1OneParamVec c d⟫ = 2 * a * c + 2 * b * d := by
  let _ := Fintype.ofFinite p1ProdP1Fan.Ray
  rw [oneParamEuclidean_inner_eq_sum, ← p1ProdP1Ray.sum_comp]
  simp only [Fin.sum_univ_four, p1ProdP1OneParamVec_zero, p1ProdP1OneParamVec_one,
    p1ProdP1OneParamVec_two, p1ProdP1OneParamVec_three]; ring

/-- Squared norm formula `‖(a, b)‖² = 2a² + 2b²` on `Γ(G)_ℝ` for `ℙ¹ × ℙ¹`. -/
theorem p1ProdP1OneParamVec_norm_sq (a b : ℝ) :
    ‖p1ProdP1OneParamVec a b‖ ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, p1ProdP1OneParamVec_inner]; ring

/-- Primitive collections of `ℙ¹ × ℙ¹` are `{0, 1}` and `{2, 3}` (§6.3, line 1970). -/
theorem p1ProdP1_isPrimitiveCollection_iff (C : Finset p1ProdP1Fan.Ray) :
    p1ProdP1Fan.IsPrimitiveCollection C ↔
      C = {p1ProdP1Ray 0, p1ProdP1Ray 1} ∨ C = {p1ProdP1Ray 2, p1ProdP1Ray 3} := by
  rw [isPrimitiveCollection_planarCyclicFan_fin4_iff]; exact Iff.rfl

/-- Unstable states `𝓛(ℙ¹ × ℙ¹)` consist of the 7 sets `∅, {0}, {1}, {0,1}, {2}, {3}, {2,3}`
(`main.tex` line 1970). -/
theorem p1ProdP1_unstableStateFinset_iff (S : Finset p1ProdP1Fan.Ray) :
    S ∈ unstableStateFinset p1ProdP1Fan ↔
      S = ∅ ∨ S = {p1ProdP1Ray 0} ∨ S = {p1ProdP1Ray 1} ∨
        S = {p1ProdP1Ray 0, p1ProdP1Ray 1} ∨
        S = {p1ProdP1Ray 2} ∨ S = {p1ProdP1Ray 3} ∨
        S = {p1ProdP1Ray 2, p1ProdP1Ray 3} := by
  rw [mem_unstableStateFinset_planarCyclicFan_fin4_iff]; exact Iff.rfl

/-- Subspace equality `W₀ = W₁ = W₀₁ = span {(0, 0, 1, 1)}` (`main.tex` lines 1982–1984). -/
theorem p1ProdP1_toricStateSubspace_01_eq {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z = {p1ProdP1Ray 0} ∨ Z = {p1ProdP1Ray 1} ∨ Z = {p1ProdP1Ray 0, p1ProdP1Ray 1}) :
    toricStateSubspace p1ProdP1Fan Z = toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 0} ∧
    ∀ v : OneParamEuclidean p1ProdP1Fan,
      v ∈ toricStateSubspace p1ProdP1Fan Z ↔ ∃ b : ℝ, v = p1ProdP1OneParamVec 0 b := by
  have heq : toricStateSubspace p1ProdP1Fan Z = toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 0} := by
    ext v; obtain ⟨⟨a, b⟩, rfl, -⟩ := exists_unique_p1ProdP1OneParamVec v
    rcases hZ with rfl | rfl | rfl <;>
      simp [mem_toricStateSubspace_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨heq, fun v ↦ ?_⟩
  rw [heq]; constructor
  · intro hv; obtain ⟨⟨a, b⟩, rfl, -⟩ := exists_unique_p1ProdP1OneParamVec v
    have ha : a = 0 := by
      simpa using mem_toricStateSubspace_iff.mp hv (p1ProdP1Ray 0) (Finset.mem_singleton_self _)
    exact ⟨b, ha ▸ rfl⟩
  · rintro ⟨b, rfl⟩; exact mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ by
      rw [Finset.mem_singleton.mp hρ]; simp

/-- Subspace equality `W₂ = W₃ = W₂₃ = span {(1, 1, 0, 0)}` (`main.tex` §6.3). -/
theorem p1ProdP1_toricStateSubspace_23_eq {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z = {p1ProdP1Ray 2} ∨ Z = {p1ProdP1Ray 3} ∨ Z = {p1ProdP1Ray 2, p1ProdP1Ray 3}) :
    toricStateSubspace p1ProdP1Fan Z = toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 2} ∧
    ∀ v : OneParamEuclidean p1ProdP1Fan,
      v ∈ toricStateSubspace p1ProdP1Fan Z ↔ ∃ a : ℝ, v = p1ProdP1OneParamVec a 0 := by
  have heq : toricStateSubspace p1ProdP1Fan Z = toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 2} := by
    ext v; obtain ⟨⟨a, b⟩, rfl, -⟩ := exists_unique_p1ProdP1OneParamVec v
    rcases hZ with rfl | rfl | rfl <;>
      simp [mem_toricStateSubspace_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨heq, fun v ↦ ?_⟩
  rw [heq]; constructor
  · intro hv; obtain ⟨⟨a, b⟩, rfl, -⟩ := exists_unique_p1ProdP1OneParamVec v
    have hb : b = 0 := by
      simpa using mem_toricStateSubspace_iff.mp hv (p1ProdP1Ray 2) (Finset.mem_singleton_self _)
    exact ⟨a, hb ▸ rfl⟩
  · rintro ⟨a, rfl⟩; exact mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ by
      rw [Finset.mem_singleton.mp hρ]; simp

private theorem p1ProdP1_picardToClassReal_genDivisor (a₀ a₁ a₂ a₃ : ℝ) :
    let _ := Fintype.ofFinite p1ProdP1Fan.Ray
    picardToClassReal p1ProdP1Fan (p1ProdP1GenDivisor a₀ a₁ a₂ a₃) =
      ∑ ρ : p1ProdP1Fan.Ray, ![a₀, a₁, a₂, a₃] (p1ProdP1Ray.symm ρ) •
        ((1 : ℝ) ⊗ₜ[ℤ] p1ProdP1Fan.coxRayWeight ρ) := by
  dsimp only; rw [← p1ProdP1Ray.sum_comp, Fin.sum_univ_four]
  simp only [Equiv.symm_apply_apply, p1ProdP1GenDivisor_eq_sum, map_add, map_smul,
    picardToReal_apply, picardToClassReal_tmul, picardToClassGroupHom_picardPrimeDivisorOfIsRegular,
    Fan.coxRayWeight_apply]
  rfl

private theorem p1ProdP1_neg_proj_gen_aux (a₀ a₁ a₂ a₃ x y : ℝ) {Z : Finset p1ProdP1Fan.Ray}
    (hwZ : p1ProdP1OneParamVec x y ∈ toricStateSubspace p1ProdP1Fan Z)
    (horth : ∀ c d : ℝ, p1ProdP1OneParamVec c d ∈ toricStateSubspace p1ProdP1Fan Z →
      (a₀ + a₁ + 2 * x) * c + (a₂ + a₃ + 2 * y) * d = 0) :
    -orthProj (toricStateSubspace p1ProdP1Fan Z)
        (picardRieszDual p1ProdP1Fan (p1ProdP1GenDivisor a₀ a₁ a₂ a₃)) =
      p1ProdP1OneParamVec x y := by
  have hneg : -p1ProdP1OneParamVec x y = p1ProdP1OneParamVec (-x) (-y) :=
    oneParamEuclidean_ext fun ρ ↦ by
      obtain ⟨k, rfl⟩ := p1ProdP1Ray.surjective ρ; fin_cases k <;> simp
  rw [neg_eq_iff_eq_neg, hneg]
  refine orthProj_toricStateSubspace_eq_of (p1ProdP1_picardToClassReal_genDivisor a₀ a₁ a₂ a₃)
    (hneg ▸ (toricStateSubspace p1ProdP1Fan Z).neg_mem hwZ) fun u hu ↦ ?_
  obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_p1ProdP1OneParamVec u
  let _ := Fintype.ofFinite p1ProdP1Fan.Ray; rw [← p1ProdP1Ray.sum_comp]
  have heq : (∑ k : Fin 4, (![a₀, a₁, a₂, a₃] (p1ProdP1Ray.symm (p1ProdP1Ray k)) -
        (p1ProdP1OneParamVec (-x) (-y)).1.ofLp (p1ProdP1Ray k)) *
      (p1ProdP1OneParamVec c d).1.ofLp (p1ProdP1Ray k)) =
      (a₀ + a₁ + 2 * x) * c + (a₂ + a₃ + 2 * y) * d := by
    simp [Fin.sum_univ_four, p1ProdP1OneParamVec_apply]; ring
  rw [heq]; exact horth c d hu

/-- Potential 1-PS `-χ_D^*` on `ℙ¹ × ℙ¹` (§6.3, eq. (6.4)). -/
noncomputable def p1ProdP1VecEmpty (a₀ a₂ : ℝ) : OneParamEuclidean p1ProdP1Fan :=
  p1ProdP1OneParamVec (-a₀ / 2) (-a₂ / 2)

/-- Potential 1-PS `-Proj_{W_Z} χ_D^*` for `Z ∈ {{0}, {1}, {0, 1}}` on `ℙ¹ × ℙ¹` (§6.3). -/
noncomputable def p1ProdP1Vec01 (a₂ : ℝ) : OneParamEuclidean p1ProdP1Fan :=
  p1ProdP1OneParamVec 0 (-a₂ / 2)

/-- Potential 1-PS `-Proj_{W_Z} χ_D^*` for `Z ∈ {{2}, {3}, {2, 3}}` on `ℙ¹ × ℙ¹` (§6.3). -/
noncomputable def p1ProdP1Vec23 (a₀ : ℝ) : OneParamEuclidean p1ProdP1Fan :=
  p1ProdP1OneParamVec (-a₀ / 2) 0

/-- Defining formula for `p1ProdP1VecEmpty`. -/
theorem p1ProdP1VecEmpty_def (a₀ a₂ : ℝ) :
    p1ProdP1VecEmpty a₀ a₂ = p1ProdP1OneParamVec (-a₀ / 2) (-a₂ / 2) := by
  delta p1ProdP1VecEmpty; rfl

/-- Defining formula for `p1ProdP1Vec01`. -/
theorem p1ProdP1Vec01_def (a₂ : ℝ) :
    p1ProdP1Vec01 a₂ = p1ProdP1OneParamVec 0 (-a₂ / 2) := by
  delta p1ProdP1Vec01; rfl

/-- Defining formula for `p1ProdP1Vec23`. -/
theorem p1ProdP1Vec23_def (a₀ : ℝ) :
    p1ProdP1Vec23 a₀ = p1ProdP1OneParamVec (-a₀ / 2) 0 := by
  delta p1ProdP1Vec23; rfl

@[simp] theorem p1ProdP1VecEmpty_norm_sq (a₀ a₂ : ℝ) :
    ‖p1ProdP1VecEmpty a₀ a₂‖ ^ 2 = (a₀ ^ 2 + a₂ ^ 2) / 2 := by
  rw [p1ProdP1VecEmpty_def, p1ProdP1OneParamVec_norm_sq]; ring

@[simp] theorem p1ProdP1Vec01_norm_sq (a₂ : ℝ) :
    ‖p1ProdP1Vec01 a₂‖ ^ 2 = a₂ ^ 2 / 2 := by
  rw [p1ProdP1Vec01_def, p1ProdP1OneParamVec_norm_sq]; ring

@[simp] theorem p1ProdP1Vec23_norm_sq (a₀ : ℝ) :
    ‖p1ProdP1Vec23 a₀‖ ^ 2 = a₀ ^ 2 / 2 := by
  rw [p1ProdP1Vec23_def, p1ProdP1OneParamVec_norm_sq]; ring

@[simp, grind =] theorem p1ProdP1VecEmpty_zero (a₀ a₂ : ℝ) :
    (p1ProdP1VecEmpty a₀ a₂).1.ofLp (p1ProdP1Ray 0) = -a₀ / 2 := by
  rw [p1ProdP1VecEmpty_def, p1ProdP1OneParamVec_zero]
@[simp, grind =] theorem p1ProdP1VecEmpty_one (a₀ a₂ : ℝ) :
    (p1ProdP1VecEmpty a₀ a₂).1.ofLp (p1ProdP1Ray 1) = -a₀ / 2 := by
  rw [p1ProdP1VecEmpty_def, p1ProdP1OneParamVec_one]
@[simp, grind =] theorem p1ProdP1VecEmpty_two (a₀ a₂ : ℝ) :
    (p1ProdP1VecEmpty a₀ a₂).1.ofLp (p1ProdP1Ray 2) = -a₂ / 2 := by
  rw [p1ProdP1VecEmpty_def, p1ProdP1OneParamVec_two]
@[simp, grind =] theorem p1ProdP1VecEmpty_three (a₀ a₂ : ℝ) :
    (p1ProdP1VecEmpty a₀ a₂).1.ofLp (p1ProdP1Ray 3) = -a₂ / 2 := by
  rw [p1ProdP1VecEmpty_def, p1ProdP1OneParamVec_three]
@[simp, grind =] theorem p1ProdP1Vec01_zero (a₂ : ℝ) :
    (p1ProdP1Vec01 a₂).1.ofLp (p1ProdP1Ray 0) = 0 := by
  rw [p1ProdP1Vec01_def, p1ProdP1OneParamVec_zero]
@[simp, grind =] theorem p1ProdP1Vec01_one (a₂ : ℝ) :
    (p1ProdP1Vec01 a₂).1.ofLp (p1ProdP1Ray 1) = 0 := by
  rw [p1ProdP1Vec01_def, p1ProdP1OneParamVec_one]
@[simp, grind =] theorem p1ProdP1Vec01_two (a₂ : ℝ) :
    (p1ProdP1Vec01 a₂).1.ofLp (p1ProdP1Ray 2) = -a₂ / 2 := by
  rw [p1ProdP1Vec01_def, p1ProdP1OneParamVec_two]
@[simp, grind =] theorem p1ProdP1Vec01_three (a₂ : ℝ) :
    (p1ProdP1Vec01 a₂).1.ofLp (p1ProdP1Ray 3) = -a₂ / 2 := by
  rw [p1ProdP1Vec01_def, p1ProdP1OneParamVec_three]
@[simp, grind =] theorem p1ProdP1Vec23_zero (a₀ : ℝ) :
    (p1ProdP1Vec23 a₀).1.ofLp (p1ProdP1Ray 0) = -a₀ / 2 := by
  rw [p1ProdP1Vec23_def, p1ProdP1OneParamVec_zero]
@[simp, grind =] theorem p1ProdP1Vec23_one (a₀ : ℝ) :
    (p1ProdP1Vec23 a₀).1.ofLp (p1ProdP1Ray 1) = -a₀ / 2 := by
  rw [p1ProdP1Vec23_def, p1ProdP1OneParamVec_one]
@[simp, grind =] theorem p1ProdP1Vec23_two (a₀ : ℝ) :
    (p1ProdP1Vec23 a₀).1.ofLp (p1ProdP1Ray 2) = 0 := by
  rw [p1ProdP1Vec23_def, p1ProdP1OneParamVec_two]
@[simp, grind =] theorem p1ProdP1Vec23_three (a₀ : ℝ) :
    (p1ProdP1Vec23 a₀).1.ofLp (p1ProdP1Ray 3) = 0 := by
  rw [p1ProdP1Vec23_def, p1ProdP1OneParamVec_three]

/-- Ray directions `(0, 0, -1, -1)` and `(-1, -1, 0, 0)` for `p1ProdP1Vec01` and
`p1ProdP1Vec23` when `0 < a₀, 0 < a₂` (`main.tex` line 2033). -/
theorem p1ProdP1Vec_ray_directions (a₀ a₂ : ℝ) :
    p1ProdP1Vec01 a₂ = (a₂ / 2) • p1ProdP1OneParamVec 0 (-1) ∧
    p1ProdP1Vec23 a₀ = (a₀ / 2) • p1ProdP1OneParamVec (-1) 0 := by
  constructor <;> apply oneParamEuclidean_ext <;> intro ρ <;>
    obtain ⟨k, rfl⟩ := p1ProdP1Ray.surjective ρ <;> fin_cases k <;> simp <;> ring

/-- General `(a₀, a₁, a₂, a₃)` projection `-Proj_{W_∅} χ_D^*` (`main.tex` lines 2002–2008). -/
theorem p1ProdP1Gen_proj_empty (a₀ a₁ a₂ a₃ : ℝ) :
    -orthProj (toricStateSubspace p1ProdP1Fan ∅)
        (picardRieszDual p1ProdP1Fan (p1ProdP1GenDivisor a₀ a₁ a₂ a₃)) =
      p1ProdP1VecEmpty (a₀ + a₁) (a₂ + a₃) :=
  p1ProdP1_neg_proj_gen_aux a₀ a₁ a₂ a₃ _ _
    (mem_toricStateSubspace_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim)
    fun _ _ _ ↦ by ring

/-- General `(a₀, a₁, a₂, a₃)` projection `-Proj_{W_Z} χ_D^*` for `Z ∈ {{0}, {1}, {0, 1}}`
(`main.tex` lines 1984–1995). -/
theorem p1ProdP1Gen_proj_01 (a₀ a₁ a₂ a₃ : ℝ) {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z = {p1ProdP1Ray 0} ∨ Z = {p1ProdP1Ray 1} ∨ Z = {p1ProdP1Ray 0, p1ProdP1Ray 1}) :
    -orthProj (toricStateSubspace p1ProdP1Fan Z)
        (picardRieszDual p1ProdP1Fan (p1ProdP1GenDivisor a₀ a₁ a₂ a₃)) =
      p1ProdP1Vec01 (a₂ + a₃) := by
  refine p1ProdP1_neg_proj_gen_aux a₀ a₁ a₂ a₃ 0 (-(a₂ + a₃) / 2)
    (((p1ProdP1_toricStateSubspace_01_eq hZ).2 _).mpr ⟨-(a₂ + a₃) / 2, rfl⟩) fun c _ hcd ↦ ?_
  obtain ⟨d', hd'⟩ := ((p1ProdP1_toricStateSubspace_01_eq hZ).2 _).mp hcd
  have hc0 : c = 0 := by
    simpa using congrArg (fun w : OneParamEuclidean p1ProdP1Fan ↦ w.1.ofLp (p1ProdP1Ray 0)) hd'
  rw [hc0]; ring

/-- General `(a₀, a₁, a₂, a₃)` projection `-Proj_{W_Z} χ_D^*` for `Z ∈ {{2}, {3}, {2, 3}}`
(`main.tex` lines 1996–2001). -/
theorem p1ProdP1Gen_proj_23 (a₀ a₁ a₂ a₃ : ℝ) {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z = {p1ProdP1Ray 2} ∨ Z = {p1ProdP1Ray 3} ∨ Z = {p1ProdP1Ray 2, p1ProdP1Ray 3}) :
    -orthProj (toricStateSubspace p1ProdP1Fan Z)
        (picardRieszDual p1ProdP1Fan (p1ProdP1GenDivisor a₀ a₁ a₂ a₃)) =
      p1ProdP1Vec23 (a₀ + a₁) := by
  refine p1ProdP1_neg_proj_gen_aux a₀ a₁ a₂ a₃ (-(a₀ + a₁) / 2) 0
    (((p1ProdP1_toricStateSubspace_23_eq hZ).2 _).mpr ⟨-(a₀ + a₁) / 2, rfl⟩) fun _ d hcd ↦ ?_
  obtain ⟨c', hc'⟩ := ((p1ProdP1_toricStateSubspace_23_eq hZ).2 _).mp hcd
  have hd0 : d = 0 := by
    simpa using congrArg (fun w : OneParamEuclidean p1ProdP1Fan ↦ w.1.ofLp (p1ProdP1Ray 2)) hc'
  rw [hd0]; ring

/-- Specialized projection `-Proj_{W_∅} χ_D^*` on `p1ProdP1Divisor a₀ a₂` (eq. (6.4)). -/
theorem p1ProdP1_proj_empty (a₀ a₂ : ℝ) :
    -orthProj (toricStateSubspace p1ProdP1Fan ∅)
        (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor a₀ a₂)) =
      p1ProdP1VecEmpty a₀ a₂ := by
  simpa [p1ProdP1GenDivisor] using p1ProdP1Gen_proj_empty a₀ 0 a₂ 0

/-- Specialized projection `-Proj_{W_Z} χ_D^*` for `Z ∈ {{0}, {1}, {0, 1}}` (eq. (6.4)). -/
theorem p1ProdP1_proj_01 (a₀ a₂ : ℝ) {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z = {p1ProdP1Ray 0} ∨ Z = {p1ProdP1Ray 1} ∨ Z = {p1ProdP1Ray 0, p1ProdP1Ray 1}) :
    -orthProj (toricStateSubspace p1ProdP1Fan Z)
        (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor a₀ a₂)) =
      p1ProdP1Vec01 a₂ := by
  simpa [p1ProdP1GenDivisor] using p1ProdP1Gen_proj_01 a₀ 0 a₂ 0 hZ

/-- Specialized projection `-Proj_{W_Z} χ_D^*` for `Z ∈ {{2}, {3}, {2, 3}}` (eq. (6.4)). -/
theorem p1ProdP1_proj_23 (a₀ a₂ : ℝ) {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z = {p1ProdP1Ray 2} ∨ Z = {p1ProdP1Ray 3} ∨ Z = {p1ProdP1Ray 2, p1ProdP1Ray 3}) :
    -orthProj (toricStateSubspace p1ProdP1Fan Z)
        (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor a₀ a₂)) =
      p1ProdP1Vec23 a₀ := by
  simpa [p1ProdP1GenDivisor] using p1ProdP1Gen_proj_23 a₀ 0 a₂ 0 hZ

/-- Piecewise worst 1-PS at `∅` on `ℙ¹ × ℙ¹`. -/
theorem p1ProdP1_worstCochar_empty {a₀ a₂ : ℝ} (hD : p1ProdP1Divisor a₀ a₂ ∈ ampleCone p1ProdP1Fan)
    (hS : (∅ : Finset p1ProdP1Fan.Ray) ∈ unstableStateFinset p1ProdP1Fan) :
    rAmpleStateWorstCochar p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
        hS =
      p1ProdP1VecEmpty a₀ a₂ :=
  eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_p1ProdP1 hD hS
    (mem_toricCandidateFinset_iff.mpr ⟨∅, Finset.Subset.rfl, p1ProdP1_proj_empty a₀ a₂,
      mem_toricStateCone_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim⟩)
    fun _ hv' ↦ by
      obtain ⟨Z, hZ, rfl, -⟩ := (mem_toricCandidateFinset_iff).mp hv'
      rw [Finset.subset_empty.mp hZ, p1ProdP1_proj_empty]

/-- Piecewise worst 1-PS at `{0}`, `{1}`, `{0, 1}` on `ℙ¹ × ℙ¹`. -/
theorem p1ProdP1_worstCochar_01 {a₀ a₂ : ℝ} (hD : p1ProdP1Divisor a₀ a₂ ∈ ampleCone p1ProdP1Fan)
    {S : Finset p1ProdP1Fan.Ray}
    (hS01 : S = {p1ProdP1Ray 0} ∨ S = {p1ProdP1Ray 1} ∨ S = {p1ProdP1Ray 0, p1ProdP1Ray 1})
    (hS : S ∈ unstableStateFinset p1ProdP1Fan) :
    rAmpleStateWorstCochar p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
        hS =
      p1ProdP1Vec01 a₂ := by
  obtain ⟨ha0, _⟩ := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mp hD
  refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_p1ProdP1 hD hS ?_ ?_
  · rw [mem_toricCandidateFinset_iff]
    refine ⟨S, Finset.Subset.rfl, p1ProdP1_proj_01 a₀ a₂ hS01,
      mem_toricStateCone_iff.mpr fun ρ hρ ↦ ?_⟩
    rcases hS01 with rfl | rfl | rfl
    · simp only [Finset.mem_singleton] at hρ; subst hρ; simp
    · simp only [Finset.mem_singleton] at hρ; subst hρ; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl <;> simp
  · intro v' hv'; rw [mem_toricCandidateFinset_iff] at hv'
    obtain ⟨Z, hZS, rfl, hv'S⟩ := hv'
    have hZsub : Z ⊆ {p1ProdP1Ray 0, p1ProdP1Ray 1} := hZS.trans (by
      rcases hS01 with rfl | rfl | rfl <;> simp)
    rcases finset_subset_pair_cases hZsub with rfl | hZ01 | hZ01 | hZ01
    · rw [p1ProdP1_proj_empty] at hv'S; have hm := mem_toricStateCone_iff.mp hv'S
      rcases hS01 with rfl | rfl | rfl
      · have h0 := hm (p1ProdP1Ray 0) (by simp); simp at h0; linarith
      · have h1 := hm (p1ProdP1Ray 1) (by simp); simp at h1; linarith
      · have h0 := hm (p1ProdP1Ray 0) (by simp); simp at h0; linarith
    · rw [p1ProdP1_proj_01 a₀ a₂ (Or.inl hZ01)]
    · rw [p1ProdP1_proj_01 a₀ a₂ (Or.inr (Or.inl hZ01))]
    · rw [p1ProdP1_proj_01 a₀ a₂ (Or.inr (Or.inr hZ01))]

/-- Piecewise worst 1-PS at `{2}`, `{3}`, `{2, 3}` on `ℙ¹ × ℙ¹`. -/
theorem p1ProdP1_worstCochar_23 {a₀ a₂ : ℝ} (hD : p1ProdP1Divisor a₀ a₂ ∈ ampleCone p1ProdP1Fan)
    {S : Finset p1ProdP1Fan.Ray}
    (hS23 : S = {p1ProdP1Ray 2} ∨ S = {p1ProdP1Ray 3} ∨ S = {p1ProdP1Ray 2, p1ProdP1Ray 3})
    (hS : S ∈ unstableStateFinset p1ProdP1Fan) :
    rAmpleStateWorstCochar p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
        hS =
      p1ProdP1Vec23 a₀ := by
  obtain ⟨_, ha2⟩ := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mp hD
  refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_p1ProdP1 hD hS ?_ ?_
  · rw [mem_toricCandidateFinset_iff]
    refine ⟨S, Finset.Subset.rfl, p1ProdP1_proj_23 a₀ a₂ hS23,
      mem_toricStateCone_iff.mpr fun ρ hρ ↦ ?_⟩
    rcases hS23 with rfl | rfl | rfl
    · simp only [Finset.mem_singleton] at hρ; subst hρ; simp
    · simp only [Finset.mem_singleton] at hρ; subst hρ; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl <;> simp
  · intro v' hv'; rw [mem_toricCandidateFinset_iff] at hv'
    obtain ⟨Z, hZS, rfl, hv'S⟩ := hv'
    have hZsub : Z ⊆ {p1ProdP1Ray 2, p1ProdP1Ray 3} := hZS.trans (by
      rcases hS23 with rfl | rfl | rfl <;> simp)
    rcases finset_subset_pair_cases hZsub with rfl | hZ23 | hZ23 | hZ23
    · rw [p1ProdP1_proj_empty] at hv'S; have hm := mem_toricStateCone_iff.mp hv'S
      rcases hS23 with rfl | rfl | rfl
      · have h2 := hm (p1ProdP1Ray 2) (by simp); simp at h2; linarith
      · have h3 := hm (p1ProdP1Ray 3) (by simp); simp at h3; linarith
      · have h2 := hm (p1ProdP1Ray 2) (by simp); simp at h2; linarith
    · rw [p1ProdP1_proj_23 a₀ a₂ (Or.inl hZ23)]
    · rw [p1ProdP1_proj_23 a₀ a₂ (Or.inr (Or.inl hZ23))]
    · rw [p1ProdP1_proj_23 a₀ a₂ (Or.inr (Or.inr hZ23))]

/-! ### 4. Wall Enumeration and Semi-Chamber Decomposition (§6.4, lines 2034–2069) -/

private theorem p1ProdP1_subspace_insert_eq_or_bot {Z : Finset p1ProdP1Fan.Ray}
    (hZ : Z ∈ unstableStateFinset p1ProdP1Fan) (hZne : Z ≠ ∅) (k : Fin 4) :
    toricStateSubspace p1ProdP1Fan (insert (p1ProdP1Ray k) Z) =
        toricStateSubspace p1ProdP1Fan Z ∨
      toricStateSubspace p1ProdP1Fan (insert (p1ProdP1Ray k) Z) = ⊥ := by
  have hsub (h : ∀ v ∈ toricStateSubspace p1ProdP1Fan Z, v.1.ofLp (p1ProdP1Ray k) = 0) :
      toricStateSubspace p1ProdP1Fan (insert (p1ProdP1Ray k) Z) =
        toricStateSubspace p1ProdP1Fan Z :=
    le_antisymm (toricStateSubspace_antitone (Finset.subset_insert _ _)) fun v hv ↦
      mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ (Finset.mem_insert.mp hρ).elim
        (fun e ↦ e ▸ h v hv) (mem_toricStateSubspace_iff.mp hv ρ)
  have h0eq : p1ProdP1OneParamVec 0 0 = 0 :=
    oneParamEuclidean_ext fun ρ ↦ by
      obtain ⟨m, rfl⟩ := p1ProdP1Ray.surjective ρ
      change (p1ProdP1OneParamVec 0 0).1.ofLp (p1ProdP1Ray m) = 0
      fin_cases m <;> simp
  have hcase : (Z = {p1ProdP1Ray 0} ∨ Z = {p1ProdP1Ray 1} ∨ Z = {p1ProdP1Ray 0, p1ProdP1Ray 1}) ∨
      (Z = {p1ProdP1Ray 2} ∨ Z = {p1ProdP1Ray 3} ∨ Z = {p1ProdP1Ray 2, p1ProdP1Ray 3}) := by
    rcases (p1ProdP1_unstableStateFinset_iff Z).mp hZ with
        rfl | h | h | h | h | h | h
    · exact (hZne rfl).elim
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hcase with h01 | h23 <;> fin_cases k
  · left; exact hsub fun v hv ↦ by
      obtain ⟨b, rfl⟩ := ((p1ProdP1_toricStateSubspace_01_eq h01).2 v).mp hv; simp
  · left; exact hsub fun v hv ↦ by
      obtain ⟨b, rfl⟩ := ((p1ProdP1_toricStateSubspace_01_eq h01).2 v).mp hv; simp
  · right; refine eq_bot_iff.mpr fun v hv ↦ ?_
    obtain ⟨b, rfl⟩ := ((p1ProdP1_toricStateSubspace_01_eq h01).2 v).mp
      (toricStateSubspace_antitone (Finset.subset_insert _ _) hv)
    have hb := mem_toricStateSubspace_iff.mp hv (p1ProdP1Ray 2) (Finset.mem_insert_self _ _)
    simp only [p1ProdP1OneParamVec_two] at hb; subst hb; exact h0eq
  · right; refine eq_bot_iff.mpr fun v hv ↦ ?_
    obtain ⟨b, rfl⟩ := ((p1ProdP1_toricStateSubspace_01_eq h01).2 v).mp
      (toricStateSubspace_antitone (Finset.subset_insert _ _) hv)
    have hb := mem_toricStateSubspace_iff.mp hv (p1ProdP1Ray 3) (Finset.mem_insert_self _ _)
    simp only [p1ProdP1OneParamVec_three] at hb; subst hb; exact h0eq
  · right; refine eq_bot_iff.mpr fun v hv ↦ ?_
    obtain ⟨a, rfl⟩ := ((p1ProdP1_toricStateSubspace_23_eq h23).2 v).mp
      (toricStateSubspace_antitone (Finset.subset_insert _ _) hv)
    have ha := mem_toricStateSubspace_iff.mp hv (p1ProdP1Ray 0) (Finset.mem_insert_self _ _)
    simp only [p1ProdP1OneParamVec_zero] at ha; subst ha; exact h0eq
  · right; refine eq_bot_iff.mpr fun v hv ↦ ?_
    obtain ⟨a, rfl⟩ := ((p1ProdP1_toricStateSubspace_23_eq h23).2 v).mp
      (toricStateSubspace_antitone (Finset.subset_insert _ _) hv)
    have ha := mem_toricStateSubspace_iff.mp hv (p1ProdP1Ray 1) (Finset.mem_insert_self _ _)
    simp only [p1ProdP1OneParamVec_one] at ha; subst ha; exact h0eq
  · left; exact hsub fun v hv ↦ by
      obtain ⟨a, rfl⟩ := ((p1ProdP1_toricStateSubspace_23_eq h23).2 v).mp hv; simp
  · left; exact hsub fun v hv ↦ by
      obtain ⟨a, rfl⟩ := ((p1ProdP1_toricStateSubspace_23_eq h23).2 v).mp hv; simp

private theorem p1ProdP1_proj_neg_ne_zero {a₀ a₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂) :
    p1ProdP1Vec01 a₂ ≠ 0 ∧ p1ProdP1Vec23 a₀ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 2)) h
    rw [p1ProdP1Vec01_two] at h2; change -a₂ / 2 = 0 at h2; linarith
  · have h0 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 0)) h
    rw [p1ProdP1Vec23_zero] at h0; change -a₀ / 2 = 0 at h0; linarith

/-- **No type-one walls on `ℙ¹ × ℙ¹`** (`main.tex` lines 2055–2056). -/
theorem not_isTypeOneWall_p1ProdP1Fan : ∀ H : Set (PicardReal p1ProdP1Fan),
    ¬ IsTypeOneWall p1ProdP1Fan H := by
  rintro H hH
  rw [isTypeOneWall_def] at hH
  obtain ⟨⟨D₀, hD₀H⟩, hsub, Z, ρ, hZ, _, hcod, rfl⟩ := hH
  rw [finrank_toricStateSubspace_insert_add_one_iff] at hcod
  obtain ⟨⟨b₀, b₂⟩, hbD⟩ := (exists_unique_p1ProdP1Divisor D₀).exists
  dsimp only at hbD; subst hbD
  obtain ⟨hb0, hb2⟩ := (mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mp (hsub.subset hD₀H)
  obtain ⟨k, rfl⟩ := p1ProdP1Ray.surjective ρ
  have hp' := congrArg Neg.neg (mem_toricProjEqualLocus_iff.mp hD₀H).2
  change -orthProj _ _ = -orthProj _ _ at hp'
  by_cases hZe : Z = ∅
  · subst hZe; rw [p1ProdP1_proj_empty] at hp'
    fin_cases k
    · change p1ProdP1VecEmpty b₀ b₂ = -orthProj (toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 0})
          (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor b₀ b₂)) at hp'
      rw [p1ProdP1_proj_01 b₀ b₂ (Or.inl rfl)] at hp'
      have h0 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 0)) hp'
      simp only [p1ProdP1VecEmpty_zero, p1ProdP1Vec01_zero] at h0; linarith
    · change p1ProdP1VecEmpty b₀ b₂ = -orthProj (toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 1})
          (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor b₀ b₂)) at hp'
      rw [p1ProdP1_proj_01 b₀ b₂ (Or.inr (Or.inl rfl))] at hp'
      have h0 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 0)) hp'
      simp only [p1ProdP1VecEmpty_zero, p1ProdP1Vec01_zero] at h0; linarith
    · change p1ProdP1VecEmpty b₀ b₂ = -orthProj (toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 2})
          (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor b₀ b₂)) at hp'
      rw [p1ProdP1_proj_23 b₀ b₂ (Or.inl rfl)] at hp'
      have h2 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 2)) hp'
      simp only [p1ProdP1VecEmpty_two, p1ProdP1Vec23_two] at h2; linarith
    · change p1ProdP1VecEmpty b₀ b₂ = -orthProj (toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 3})
          (picardRieszDual p1ProdP1Fan (p1ProdP1Divisor b₀ b₂)) at hp'
      rw [p1ProdP1_proj_23 b₀ b₂ (Or.inr (Or.inl rfl))] at hp'
      have h2 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 2)) hp'
      simp only [p1ProdP1VecEmpty_two, p1ProdP1Vec23_two] at h2; linarith
  · rcases p1ProdP1_subspace_insert_eq_or_bot hZ hZe k with heq | hbot
    · rw [heq] at hcod; exact lt_irrefl _ hcod
    · rw [hbot, orthProj_bot, neg_zero] at hp'
      rcases (p1ProdP1_unstableStateFinset_iff Z).mp hZ with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hZe rfl
      · rw [p1ProdP1_proj_01 b₀ b₂ (Or.inl rfl)] at hp'
        exact (p1ProdP1_proj_neg_ne_zero hb0 hb2).1 hp'
      · rw [p1ProdP1_proj_01 b₀ b₂ (Or.inr (Or.inl rfl))] at hp'
        exact (p1ProdP1_proj_neg_ne_zero hb0 hb2).1 hp'
      · rw [p1ProdP1_proj_01 b₀ b₂ (Or.inr (Or.inr rfl))] at hp'
        exact (p1ProdP1_proj_neg_ne_zero hb0 hb2).1 hp'
      · rw [p1ProdP1_proj_23 b₀ b₂ (Or.inl rfl)] at hp'
        exact (p1ProdP1_proj_neg_ne_zero hb0 hb2).2 hp'
      · rw [p1ProdP1_proj_23 b₀ b₂ (Or.inr (Or.inl rfl))] at hp'
        exact (p1ProdP1_proj_neg_ne_zero hb0 hb2).2 hp'
      · rw [p1ProdP1_proj_23 b₀ b₂ (Or.inr (Or.inr rfl))] at hp'
        exact (p1ProdP1_proj_neg_ne_zero hb0 hb2).2 hp'


end P1ProdP1Setup

end Papers.arxiv_2102_02686
