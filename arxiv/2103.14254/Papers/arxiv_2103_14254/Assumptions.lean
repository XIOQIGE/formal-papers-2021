module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "On Efficient Aggregation of Distributed Energy Resources", arXiv:2103.14254,
   https://arxiv.org/abs/2103.14254. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv

/-!
# Prosumer Utility and Generator Cost Assumptions

Formalizes the participant-level assumptions and single-agent optimality lemmas from Section II of
*On Efficient Aggregation of Distributed Energy Resources* (`arXiv:2103.14254`,
`direct_model.tex`), together with boundary-derivative and
nonpositive-price characterizations:

1. **Prosumer utility and generator cost assumptions (`assum:prosu`, `assum:gene`)**:
   `IsProsumerUtility` and `IsGeneratorCost`, `_def`/`_iff` characterizations, structural accessors
   (`z_pos`, `lt`, `monotoneOn`, `strictConcaveOn`, `strictConvexOn`, `continuousOn`,
   `differentiableOn`, `differentiableAt`, `tendsto_deriv_nhdsGT`, `tendsto_deriv_nhdsLT`,
   `strictAntiOn_deriv`, `strictMonoOn_deriv`, `deriv_pos`, `strictMonoOn`), and canonical inverse
   marginal functions `utilityInv` and `costInv`.
2. **Direct prosumer and generator problems (`lem:prosdirect`, `lem:geneopt`)**:
   `directProsumerPayoff`, `directProsumerNetPayoff`, `isMaxOn_directProsumerNetPayoff_iff`,
   `existsUnique_directProsumerOpt`, `posPart_sub_negPart`, `directGeneratorPayoff`,
   `isMaxOn_directGeneratorPayoff_iff`, and `existsUnique_directGeneratorOpt`.
3. **Boundary slopes and nonpositive-price corner optima**:
   `hasDerivWithinAt_nonneg_of_isProsumerUtility`, `isMaxOn_directProsumerNetPayoff_of_nonpos`,
   `hasDerivWithinAt_nonneg_of_isGeneratorCost`, and `isMaxOn_directGeneratorPayoff_of_nonpos`.

## Main declarations

- `Papers.arxiv_2103_14254.IsProsumerUtility`, `Papers.arxiv_2103_14254.IsGeneratorCost`
- `Papers.arxiv_2103_14254.utilityInv`, `Papers.arxiv_2103_14254.costInv`
- `Papers.arxiv_2103_14254.directProsumerPayoff`,
  `Papers.arxiv_2103_14254.directProsumerNetPayoff`,
  `Papers.arxiv_2103_14254.isMaxOn_directProsumerNetPayoff_iff`,
  `Papers.arxiv_2103_14254.existsUnique_directProsumerOpt`,
  `Papers.arxiv_2103_14254.posPart_sub_negPart`
- `Papers.arxiv_2103_14254.directGeneratorPayoff`,
  `Papers.arxiv_2103_14254.isMaxOn_directGeneratorPayoff_iff`,
  `Papers.arxiv_2103_14254.existsUnique_directGeneratorOpt`
- `Papers.arxiv_2103_14254.hasDerivWithinAt_nonneg_of_isProsumerUtility`,
  `Papers.arxiv_2103_14254.isMaxOn_directProsumerNetPayoff_of_nonpos`,
  `Papers.arxiv_2103_14254.hasDerivWithinAt_nonneg_of_isGeneratorCost`,
  `Papers.arxiv_2103_14254.isMaxOn_directGeneratorPayoff_of_nonpos`

## Source correspondence

- ``: `IsProsumerUtility`, `utilityInv`
- ``, ``, ``:
  `directProsumerPayoff`, `directProsumerNetPayoff`, `isMaxOn_directProsumerNetPayoff_iff`,
  `existsUnique_directProsumerOpt`, `posPart_sub_negPart`
- ``: `IsGeneratorCost`, `costInv`
- ``, ``, ``:
  `directGeneratorPayoff`, `isMaxOn_directGeneratorPayoff_iff`, `existsUnique_directGeneratorOpt`

## Formalization Notes

None for the single-agent problems at strictly positive prices (`0 < lam`). At nonpositive prices
(`lam ≤ 0`), the unique maximizer occurs at the lower box boundary (`C - Z` or `yLo`) rather
than at an interior root of the derivative.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_14254

/-! ### 1. Prosumer Utility and Generator Cost Assumptions -/

section Assumptions

/-- Prosumer consumption utility condition: `u` is increasing (`MonotoneOn`), strictly concave, and
continuous on `[0, Z]` with `0 < Z`, differentiable on `(0, Z)`, and satisfies the boundary slope
limits `deriv u z → ∞` as `z → 0⁺` and `deriv u z → 0` as `z → Z⁻`. -/
def IsProsumerUtility (Z : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < Z ∧ MonotoneOn u (Icc 0 Z) ∧ StrictConcaveOn ℝ (Icc 0 Z) u ∧
    ContinuousOn u (Icc 0 Z) ∧ DifferentiableOn ℝ u (Ioo 0 Z) ∧
    Tendsto (deriv u) (𝓝[>] 0) atTop ∧ Tendsto (deriv u) (𝓝[<] Z) (𝓝 0)

theorem isProsumerUtility_def (Z : ℝ) (u : ℝ → ℝ) :
    IsProsumerUtility Z u = (0 < Z ∧ MonotoneOn u (Icc 0 Z) ∧ StrictConcaveOn ℝ (Icc 0 Z) u ∧
      ContinuousOn u (Icc 0 Z) ∧ DifferentiableOn ℝ u (Ioo 0 Z) ∧
      Tendsto (deriv u) (𝓝[>] 0) atTop ∧ Tendsto (deriv u) (𝓝[<] Z) (𝓝 0)) := rfl

@[simp, grind =]
theorem isProsumerUtility_iff (Z : ℝ) (u : ℝ → ℝ) :
    IsProsumerUtility Z u ↔ 0 < Z ∧ MonotoneOn u (Icc 0 Z) ∧ StrictConcaveOn ℝ (Icc 0 Z) u ∧
      ContinuousOn u (Icc 0 Z) ∧ DifferentiableOn ℝ u (Ioo 0 Z) ∧
      Tendsto (deriv u) (𝓝[>] 0) atTop ∧ Tendsto (deriv u) (𝓝[<] Z) (𝓝 0) := Iff.rfl

/-- Generator production cost condition: `c` is increasing (`MonotoneOn`), strictly convex, and
continuous on `[yLo, yHi]` with `yLo < yHi`, differentiable on `(yLo, yHi)`, and satisfies
`deriv c y → 0` as `y → yLo⁺` and `deriv c y → ∞` as `y → yHi⁻`. -/
def IsGeneratorCost (yLo yHi : ℝ) (c : ℝ → ℝ) : Prop :=
  yLo < yHi ∧ MonotoneOn c (Icc yLo yHi) ∧ StrictConvexOn ℝ (Icc yLo yHi) c ∧
    ContinuousOn c (Icc yLo yHi) ∧ DifferentiableOn ℝ c (Ioo yLo yHi) ∧
    Tendsto (deriv c) (𝓝[>] yLo) (𝓝 0) ∧ Tendsto (deriv c) (𝓝[<] yHi) atTop

theorem isGeneratorCost_def (yLo yHi : ℝ) (c : ℝ → ℝ) :
    IsGeneratorCost yLo yHi c = (yLo < yHi ∧ MonotoneOn c (Icc yLo yHi) ∧
      StrictConvexOn ℝ (Icc yLo yHi) c ∧ ContinuousOn c (Icc yLo yHi) ∧
      DifferentiableOn ℝ c (Ioo yLo yHi) ∧ Tendsto (deriv c) (𝓝[>] yLo) (𝓝 0) ∧
      Tendsto (deriv c) (𝓝[<] yHi) atTop) := rfl

@[simp, grind =]
theorem isGeneratorCost_iff (yLo yHi : ℝ) (c : ℝ → ℝ) :
    IsGeneratorCost yLo yHi c ↔ yLo < yHi ∧ MonotoneOn c (Icc yLo yHi) ∧
      StrictConvexOn ℝ (Icc yLo yHi) c ∧ ContinuousOn c (Icc yLo yHi) ∧
      DifferentiableOn ℝ c (Ioo yLo yHi) ∧ Tendsto (deriv c) (𝓝[>] yLo) (𝓝 0) ∧
      Tendsto (deriv c) (𝓝[<] yHi) atTop := Iff.rfl

section UtilityAPI

variable {Z : ℝ} {u : ℝ → ℝ}

theorem IsProsumerUtility.z_pos (hu : IsProsumerUtility Z u) : 0 < Z := hu.1

theorem IsProsumerUtility.monotoneOn (hu : IsProsumerUtility Z u) :
    MonotoneOn u (Icc 0 Z) := hu.2.1

theorem IsProsumerUtility.strictConcaveOn (hu : IsProsumerUtility Z u) :
    StrictConcaveOn ℝ (Icc 0 Z) u := hu.2.2.1

theorem IsProsumerUtility.continuousOn (hu : IsProsumerUtility Z u) :
    ContinuousOn u (Icc 0 Z) := hu.2.2.2.1

theorem IsProsumerUtility.differentiableOn (hu : IsProsumerUtility Z u) :
    DifferentiableOn ℝ u (Ioo 0 Z) := hu.2.2.2.2.1

theorem IsProsumerUtility.tendsto_deriv_nhdsGT (hu : IsProsumerUtility Z u) :
    Tendsto (deriv u) (𝓝[>] 0) atTop := hu.2.2.2.2.2.1

theorem IsProsumerUtility.tendsto_deriv_nhdsLT (hu : IsProsumerUtility Z u) :
    Tendsto (deriv u) (𝓝[<] Z) (𝓝 0) := hu.2.2.2.2.2.2

theorem IsProsumerUtility.differentiableAt (hu : IsProsumerUtility Z u) {z : ℝ}
    (hz : z ∈ Ioo 0 Z) : DifferentiableAt ℝ u z :=
  (hu.differentiableOn z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)

theorem IsProsumerUtility.strictAntiOn_deriv (hu : IsProsumerUtility Z u) :
    StrictAntiOn (deriv u) (Ioo 0 Z) :=
  (hu.strictConcaveOn.subset Ioo_subset_Icc_self (convex_Ioo 0 Z)).strictAntiOn_deriv fun _ hz ↦
    hu.differentiableAt hz

theorem IsProsumerUtility.deriv_pos (hu : IsProsumerUtility Z u) {z : ℝ} (hz : z ∈ Ioo 0 Z) :
    0 < deriv u z := by
  have hnonneg : ∀ w ∈ Ioo 0 Z, 0 ≤ deriv u w := fun w hw ↦ by
    by_contra hneg
    push Not at hneg
    have hmem : ∀ᶠ t in 𝓝[<] Z, deriv u t < deriv u w := by
      filter_upwards [Ioo_mem_nhdsLT hw.2] with t ht
      exact hu.strictAntiOn_deriv hw ⟨hw.1.trans ht.1, ht.2⟩ ht.1
    have hlim := le_of_tendsto hu.tendsto_deriv_nhdsLT (hmem.mono fun _ ht ↦ ht.le)
    linarith
  obtain ⟨w, hzw, hwZ⟩ := exists_between hz.2
  exact (hnonneg w ⟨hz.1.trans hzw, hwZ⟩).trans_lt
    (hu.strictAntiOn_deriv hz ⟨hz.1.trans hzw, hwZ⟩ hzw)

theorem IsProsumerUtility.strictMonoOn (hu : IsProsumerUtility Z u) : StrictMonoOn u (Icc 0 Z) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 Z) hu.continuousOn fun _ hx ↦
    hu.deriv_pos (by simpa [interior_Icc] using hx)

/-- Any right- or left-sided derivative of a prosumer utility within `[0, Z]` is nonnegative. -/
theorem hasDerivWithinAt_nonneg_of_isProsumerUtility {Z : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) {d z : ℝ}
    (hd : HasDerivWithinAt u d (Icc 0 Z) z) (hz : z ∈ Icc 0 Z) : 0 ≤ d := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  rcases lt_or_eq_of_le hz.2 with hzZ | rfl
  · have hle : 𝓝[>] z ≤ 𝓝[Icc 0 Z \ {z}] z :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hzZ)
        fun t ht ↦ ⟨⟨hz.1.trans ht.1.le, ht.2.le⟩, ht.1.ne'⟩))
    have hnonneg : ∀ᶠ t in 𝓝[>] z, 0 ≤ slope u z t := by
      filter_upwards [Ioo_mem_nhdsGT hzZ] with t ht
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (hu.monotoneOn hz ⟨hz.1.trans ht.1.le, ht.2.le⟩ ht.1.le))
        (sub_pos.2 ht.1).le
    exact ge_of_tendsto (hd.mono_left hle) hnonneg
  · have hle : 𝓝[<] z ≤ 𝓝[Icc 0 z \ {z}] z :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hu.z_pos)
        fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩))
    have hnonneg : ∀ᶠ t in 𝓝[<] z, 0 ≤ slope u z t := by
      filter_upwards [Ioo_mem_nhdsLT hu.z_pos] with t ht
      rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.2 (hu.monotoneOn ⟨ht.1.le, ht.2.le⟩ hz ht.2.le))
        (sub_neg.2 ht.2).le
    exact ge_of_tendsto (hd.mono_left hle) hnonneg

/-- For any positive price `p > 0`, there exists a unique interior consumption level `z ∈ (0, Z)`
satisfying `deriv u z = p`. -/
theorem existsUnique_deriv_eq_of_isProsumerUtility (hu : IsProsumerUtility Z u) {p : ℝ}
    (hp : 0 < p) : ∃! z : ℝ, z ∈ Ioo 0 Z ∧ deriv u z = p := by
  have h1 := hu.tendsto_deriv_nhdsGT.eventually (eventually_gt_atTop p)
  have h2 := hu.tendsto_deriv_nhdsLT.eventually (Iio_mem_nhds hp)
  obtain ⟨a, hpa, ha⟩ := (h1.and (Ioo_mem_nhdsGT hu.z_pos)).exists
  obtain ⟨b, hpb, hb⟩ := (h2.and (Ioo_mem_nhdsLT hu.z_pos)).exists
  have hconv : OrdConnected (deriv u '' Ioo 0 Z) :=
    ordConnected_Ioo.image_deriv fun _ hz ↦ hu.differentiableAt hz
  have hmem : p ∈ deriv u '' Ioo 0 Z :=
    hconv.out ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ⟨le_of_lt hpb, le_of_lt hpa⟩
  obtain ⟨z, hz, hzp⟩ := hmem
  exact ⟨z, ⟨hz, hzp⟩, fun w ⟨hw, hwp⟩ ↦
    hu.strictAntiOn_deriv.injOn hw hz (hwp.trans hzp.symm)⟩

/-- Canonical marginal-utility inverse `z(p) ∈ (0, Z)` solving `deriv u z = p` for `p > 0`. -/
noncomputable def utilityInv (u : ℝ → ℝ) (Z p : ℝ) : ℝ :=
  Classical.epsilon (fun z ↦ z ∈ Ioo 0 Z ∧ deriv u z = p)

theorem utilityInv_def (u : ℝ → ℝ) (Z p : ℝ) :
    utilityInv u Z p = Classical.epsilon (fun z ↦ z ∈ Ioo 0 Z ∧ deriv u z = p) := rfl

theorem utilityInv_mem (hu : IsProsumerUtility Z u) {p : ℝ} (hp : 0 < p) :
    utilityInv u Z p ∈ Ioo 0 Z :=
  (Classical.epsilon_spec (existsUnique_deriv_eq_of_isProsumerUtility hu hp).exists).1

theorem deriv_utilityInv (hu : IsProsumerUtility Z u) {p : ℝ} (hp : 0 < p) :
    deriv u (utilityInv u Z p) = p :=
  (Classical.epsilon_spec (existsUnique_deriv_eq_of_isProsumerUtility hu hp).exists).2

theorem utilityInv_eq_of_deriv_eq (hu : IsProsumerUtility Z u) {p z : ℝ} (hp : 0 < p)
    (hz : z ∈ Ioo 0 Z) (hdz : deriv u z = p) : utilityInv u Z p = z :=
  (existsUnique_deriv_eq_of_isProsumerUtility hu hp).unique
    ⟨utilityInv_mem hu hp, deriv_utilityInv hu hp⟩ ⟨hz, hdz⟩

theorem utilityInv_antitone (hu : IsProsumerUtility Z u) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hle : p₁ ≤ p₂) : utilityInv u Z p₂ ≤ utilityInv u Z p₁ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hle
  by_contra hlt
  push Not at hlt
  have hderiv := hu.strictAntiOn_deriv (utilityInv_mem hu hp₁) (utilityInv_mem hu hp₂) hlt
  rw [deriv_utilityInv hu hp₁, deriv_utilityInv hu hp₂] at hderiv
  linarith

theorem utilityInv_strictAnti (hu : IsProsumerUtility Z u) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hlt : p₁ < p₂) : utilityInv u Z p₂ < utilityInv u Z p₁ := by
  have hp₂ : 0 < p₂ := hp₁.trans hlt
  rcases eq_or_lt_of_le (utilityInv_antitone hu hp₁ hlt.le) with heq | hres
  · exfalso
    have h1 := deriv_utilityInv hu hp₁
    have h2 := deriv_utilityInv hu hp₂
    rw [heq] at h2
    linarith
  · exact hres

end UtilityAPI

section CostAPI

variable {yLo yHi : ℝ} {c : ℝ → ℝ}

theorem IsGeneratorCost.lt (hc : IsGeneratorCost yLo yHi c) : yLo < yHi := hc.1

theorem IsGeneratorCost.monotoneOn (hc : IsGeneratorCost yLo yHi c) :
    MonotoneOn c (Icc yLo yHi) := hc.2.1

theorem IsGeneratorCost.strictConvexOn (hc : IsGeneratorCost yLo yHi c) :
    StrictConvexOn ℝ (Icc yLo yHi) c := hc.2.2.1

theorem IsGeneratorCost.continuousOn (hc : IsGeneratorCost yLo yHi c) :
    ContinuousOn c (Icc yLo yHi) := hc.2.2.2.1

theorem IsGeneratorCost.differentiableOn (hc : IsGeneratorCost yLo yHi c) :
    DifferentiableOn ℝ c (Ioo yLo yHi) := hc.2.2.2.2.1

theorem IsGeneratorCost.tendsto_deriv_nhdsGT (hc : IsGeneratorCost yLo yHi c) :
    Tendsto (deriv c) (𝓝[>] yLo) (𝓝 0) := hc.2.2.2.2.2.1

theorem IsGeneratorCost.tendsto_deriv_nhdsLT (hc : IsGeneratorCost yLo yHi c) :
    Tendsto (deriv c) (𝓝[<] yHi) atTop := hc.2.2.2.2.2.2

theorem IsGeneratorCost.differentiableAt (hc : IsGeneratorCost yLo yHi c) {y : ℝ}
    (hy : y ∈ Ioo yLo yHi) : DifferentiableAt ℝ c y :=
  (hc.differentiableOn y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)

theorem IsGeneratorCost.strictMonoOn_deriv (hc : IsGeneratorCost yLo yHi c) :
    StrictMonoOn (deriv c) (Ioo yLo yHi) :=
  (hc.strictConvexOn.subset Ioo_subset_Icc_self (convex_Ioo yLo yHi)).strictMonoOn_deriv fun _ hy ↦
    hc.differentiableAt hy

theorem IsGeneratorCost.deriv_pos (hc : IsGeneratorCost yLo yHi c) {y : ℝ}
    (hy : y ∈ Ioo yLo yHi) : 0 < deriv c y := by
  have hnonneg : ∀ w ∈ Ioo yLo yHi, 0 ≤ deriv c w := fun w hw ↦ by
    by_contra hneg
    push Not at hneg
    have hmem : ∀ᶠ t in 𝓝[>] yLo, deriv c t < deriv c w := by
      filter_upwards [Ioo_mem_nhdsGT hw.1] with t ht
      exact hc.strictMonoOn_deriv ⟨ht.1, ht.2.trans hw.2⟩ hw ht.2
    have hlim := le_of_tendsto hc.tendsto_deriv_nhdsGT (hmem.mono fun _ ht ↦ ht.le)
    linarith
  obtain ⟨w, hyw, hwy⟩ := exists_between hy.1
  exact (hnonneg w ⟨hyw, hwy.trans hy.2⟩).trans_lt
    (hc.strictMonoOn_deriv ⟨hyw, hwy.trans hy.2⟩ hy hwy)

theorem IsGeneratorCost.strictMonoOn (hc : IsGeneratorCost yLo yHi c) :
    StrictMonoOn c (Icc yLo yHi) :=
  strictMonoOn_of_deriv_pos (convex_Icc yLo yHi) hc.continuousOn fun _ hy ↦
    hc.deriv_pos (by simpa [interior_Icc] using hy)

/-- Any right- or left-sided derivative of a generator cost within `[yLo, yHi]` is nonnegative. -/
theorem hasDerivWithinAt_nonneg_of_isGeneratorCost {yLo yHi : ℝ} {c : ℝ → ℝ}
    (hc : IsGeneratorCost yLo yHi c) {d y : ℝ}
    (hd : HasDerivWithinAt c d (Icc yLo yHi) y) (hy : y ∈ Icc yLo yHi) : 0 ≤ d := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  rcases lt_or_eq_of_le hy.2 with hyHi | rfl
  · have hle : 𝓝[>] y ≤ 𝓝[Icc yLo yHi \ {y}] y :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hyHi)
        fun t ht ↦ ⟨⟨hy.1.trans ht.1.le, ht.2.le⟩, ht.1.ne'⟩))
    have hnonneg : ∀ᶠ t in 𝓝[>] y, 0 ≤ slope c y t := by
      filter_upwards [Ioo_mem_nhdsGT hyHi] with t ht
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (hc.monotoneOn hy ⟨hy.1.trans ht.1.le, ht.2.le⟩ ht.1.le))
        (sub_pos.2 ht.1).le
    exact ge_of_tendsto (hd.mono_left hle) hnonneg
  · have hle : 𝓝[<] y ≤ 𝓝[Icc yLo y \ {y}] y :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hc.lt)
        fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩))
    have hnonneg : ∀ᶠ t in 𝓝[<] y, 0 ≤ slope c y t := by
      filter_upwards [Ioo_mem_nhdsLT hc.lt] with t ht
      rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.2 (hc.monotoneOn ⟨ht.1.le, ht.2.le⟩ hy ht.2.le))
        (sub_neg.2 ht.2).le
    exact ge_of_tendsto (hd.mono_left hle) hnonneg

/-- For any positive price `p > 0`, there exists a unique interior generation level
`y ∈ (yLo, yHi)` satisfying `deriv c y = p`. -/
theorem existsUnique_deriv_eq_of_isGeneratorCost (hc : IsGeneratorCost yLo yHi c) {p : ℝ}
    (hp : 0 < p) : ∃! y : ℝ, y ∈ Ioo yLo yHi ∧ deriv c y = p := by
  have h1 := hc.tendsto_deriv_nhdsGT.eventually (Iio_mem_nhds hp)
  have h2 := hc.tendsto_deriv_nhdsLT.eventually (eventually_gt_atTop p)
  obtain ⟨a, hpa, ha⟩ := (h1.and (Ioo_mem_nhdsGT hc.lt)).exists
  obtain ⟨b, hpb, hb⟩ := (h2.and (Ioo_mem_nhdsLT hc.lt)).exists
  have hconv : OrdConnected (deriv c '' Ioo yLo yHi) :=
    ordConnected_Ioo.image_deriv fun _ hy ↦ hc.differentiableAt hy
  have hmem : p ∈ deriv c '' Ioo yLo yHi :=
    hconv.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨le_of_lt hpa, le_of_lt hpb⟩
  obtain ⟨y, hy, hyp⟩ := hmem
  exact ⟨y, ⟨hy, hyp⟩, fun w ⟨hw, hwp⟩ ↦
    hc.strictMonoOn_deriv.injOn hw hy (hwp.trans hyp.symm)⟩

/-- Canonical marginal-cost inverse `y(p) ∈ (yLo, yHi)` solving `deriv c y = p` for `p > 0`. -/
noncomputable def costInv (c : ℝ → ℝ) (yLo yHi p : ℝ) : ℝ :=
  Classical.epsilon (fun y ↦ y ∈ Ioo yLo yHi ∧ deriv c y = p)

theorem costInv_def (c : ℝ → ℝ) (yLo yHi p : ℝ) :
    costInv c yLo yHi p = Classical.epsilon (fun y ↦ y ∈ Ioo yLo yHi ∧ deriv c y = p) := rfl

theorem costInv_mem (hc : IsGeneratorCost yLo yHi c) {p : ℝ} (hp : 0 < p) :
    costInv c yLo yHi p ∈ Ioo yLo yHi :=
  (Classical.epsilon_spec (existsUnique_deriv_eq_of_isGeneratorCost hc hp).exists).1

theorem deriv_costInv (hc : IsGeneratorCost yLo yHi c) {p : ℝ} (hp : 0 < p) :
    deriv c (costInv c yLo yHi p) = p :=
  (Classical.epsilon_spec (existsUnique_deriv_eq_of_isGeneratorCost hc hp).exists).2

theorem costInv_eq_of_deriv_eq (hc : IsGeneratorCost yLo yHi c) {p y : ℝ} (hp : 0 < p)
    (hy : y ∈ Ioo yLo yHi) (hdy : deriv c y = p) : costInv c yLo yHi p = y :=
  (existsUnique_deriv_eq_of_isGeneratorCost hc hp).unique
    ⟨costInv_mem hc hp, deriv_costInv hc hp⟩ ⟨hy, hdy⟩

theorem costInv_monotone (hc : IsGeneratorCost yLo yHi c) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hle : p₁ ≤ p₂) : costInv c yLo yHi p₁ ≤ costInv c yLo yHi p₂ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hle
  by_contra hlt
  push Not at hlt
  have hderiv := hc.strictMonoOn_deriv (costInv_mem hc hp₂) (costInv_mem hc hp₁) hlt
  rw [deriv_costInv hc hp₂, deriv_costInv hc hp₁] at hderiv
  linarith

theorem costInv_strictMono (hc : IsGeneratorCost yLo yHi c) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hlt : p₁ < p₂) : costInv c yLo yHi p₁ < costInv c yLo yHi p₂ := by
  have hp₂ : 0 < p₂ := hp₁.trans hlt
  rcases eq_or_lt_of_le (costInv_monotone hc hp₁ hlt.le) with heq | hres
  · exfalso
    have h1 := deriv_costInv hc hp₁
    have h2 := deriv_costInv hc hp₂
    rw [heq] at h1
    linarith
  · exact hres

end CostAPI

end Assumptions

/-! ### 2. Direct Prosumer and Generator Problems -/

section DirectAgents

/-- Prosumer payoff in the direct participation model as a function of `(x, d)`. -/
def directProsumerPayoff (C lam : ℝ) (u : ℝ → ℝ) (x d : ℝ) : ℝ :=
  lam * (x - d) + u (C + d - x)

theorem directProsumerPayoff_def (C lam : ℝ) (u : ℝ → ℝ) (x d : ℝ) :
    directProsumerPayoff C lam u x d = lam * (x - d) + u (C + d - x) := rfl

/-- Net-sale payoff `π(w)` of a direct prosumer in terms of `w = x - d`. -/
def directProsumerNetPayoff (C lam : ℝ) (u : ℝ → ℝ) (w : ℝ) : ℝ :=
  lam * w + u (C - w)

theorem directProsumerNetPayoff_def (C lam : ℝ) (u : ℝ → ℝ) (w : ℝ) :
    directProsumerNetPayoff C lam u w = lam * w + u (C - w) := rfl

@[simp, grind =]
theorem directProsumerPayoff_eq_net (C lam : ℝ) (u : ℝ → ℝ) (x d : ℝ) :
    directProsumerPayoff C lam u x d = directProsumerNetPayoff C lam u (x - d) := by
  simp [directProsumerPayoff, directProsumerNetPayoff, sub_eq_add_neg, add_assoc]

/-- Characterization of maximizers of `w ↦ lam * w + u (C - w)` on `[C - Z, C]` for `0 < lam`. -/
theorem isMaxOn_directProsumerNetPayoff_iff {Z : ℝ} {u : ℝ → ℝ} (hu : IsProsumerUtility Z u)
    {C lam w : ℝ} (hlam : 0 < lam) (hw : w ∈ Icc (C - Z) C) :
    IsMaxOn (directProsumerNetPayoff C lam u) (Icc (C - Z) C) w ↔
      w = C - utilityInv u Z lam := by
  let zStar : ℝ := utilityInv u Z lam
  have hzStar : zStar ∈ Ioo 0 Z := utilityInv_mem hu hlam
  have hdzStar : deriv u zStar = lam := deriv_utilityInv hu hlam
  have hwStar : C - zStar ∈ Icc (C - Z) C := ⟨by linarith [hzStar.2], by linarith [hzStar.1]⟩
  have hstrict : ∀ v ∈ Icc (C - Z) C, v ≠ C - zStar →
      directProsumerNetPayoff C lam u v < directProsumerNetPayoff C lam u (C - zStar) := by
    intro v hv hne
    have hzv : C - v ∈ Icc 0 Z := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hzd : C - v ≠ zStar := fun h ↦ hne (by linarith)
    have hd_u : HasDerivAt u lam zStar :=
      hdzStar ▸ (hu.differentiableAt hzStar).hasDerivAt
    have htan : u (C - v) < u zStar + lam * (C - v - zStar) := by
      rcases lt_or_gt_of_ne hzd with hlt | hgt
      · have hslope := hu.strictConcaveOn.lt_slope_of_hasDerivAt hzv
          (Ioo_subset_Icc_self hzStar) hlt hd_u
        rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hlt)] at hslope
        linarith
      · have hslope := hu.strictConcaveOn.slope_lt_of_hasDerivAt
          (Ioo_subset_Icc_self hzStar) hzv hgt hd_u
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hgt)] at hslope
        linarith
    simp only [directProsumerNetPayoff, sub_sub_cancel]
    linarith
  constructor
  · intro hmax
    by_contra hne
    exact absurd (hmax hwStar) (not_le_of_gt (hstrict w hw hne))
  · rintro rfl v hv
    rcases eq_or_ne v (C - zStar) with rfl | hne
    · exact le_rfl
    · exact (hstrict v hv hne).le

/-- At any nonpositive wholesale price `lam ≤ 0`, the unique maximizer of the direct prosumer
net-sale payoff on `[C - Z, C]` lies at the lower boundary `C - Z`. -/
theorem isMaxOn_directProsumerNetPayoff_of_nonpos {Z : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) {C lam w : ℝ} (hlam : lam ≤ 0)
    (hw : w ∈ Icc (C - Z) C) :
    IsMaxOn (directProsumerNetPayoff C lam u) (Icc (C - Z) C) w ↔ w = C - Z := by
  have hwLo : C - Z ∈ Icc (C - Z) C := ⟨le_rfl, by linarith [hu.z_pos]⟩
  have hstrict : ∀ v ∈ Icc (C - Z) C, v ≠ C - Z →
      directProsumerNetPayoff C lam u v < directProsumerNetPayoff C lam u (C - Z) := by
    intro v hv hne
    have hlt : C - Z < v := lt_of_le_of_ne hv.1 hne.symm
    have hzv : C - v ∈ Icc 0 Z := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hZ : Z ∈ Icc 0 Z := ⟨hu.z_pos.le, le_rfl⟩
    have hu_lt : u (C - v) < u Z := hu.strictMonoOn hzv hZ (by linarith)
    have hlam_le : lam * v ≤ lam * (C - Z) := mul_le_mul_of_nonpos_left hlt.le hlam
    simp only [directProsumerNetPayoff, sub_sub_cancel]
    linarith
  constructor
  · intro hmax
    by_contra hne
    exact absurd (hmax hwLo) (not_le_of_gt (hstrict w hw hne))
  · rintro rfl v hv
    rcases eq_or_ne v (C - Z) with rfl | hne
    · exact le_rfl
    · exact (hstrict v hv hne).le

/-- Under prosumer utility regularity and positive price `lam > 0`, there exists a unique optimal
net-sale decision `w* ∈ [C - Z, C]` maximizing `directProsumerNetPayoff C lam u`, which satisfies
`C - w* ∈ (0, Z)` and `deriv u (C - w*) = lam`. -/
theorem existsUnique_directProsumerOpt {Z : ℝ} {u : ℝ → ℝ} (hu : IsProsumerUtility Z u) (C : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! wStar : ℝ, wStar ∈ Icc (C - Z) C ∧
      IsMaxOn (directProsumerNetPayoff C lam u) (Icc (C - Z) C) wStar ∧
      C - wStar ∈ Ioo 0 Z ∧ deriv u (C - wStar) = lam := by
  let zStar : ℝ := utilityInv u Z lam
  let wStar : ℝ := C - zStar
  have hzStar : zStar ∈ Ioo 0 Z := utilityInv_mem hu hlam
  have hwStar : wStar ∈ Icc (C - Z) C := ⟨by linarith [hzStar.2], by linarith [hzStar.1]⟩
  have hmax : IsMaxOn (directProsumerNetPayoff C lam u) (Icc (C - Z) C) wStar :=
    (isMaxOn_directProsumerNetPayoff_iff hu hlam hwStar).2 rfl
  refine ⟨wStar, ⟨hwStar, hmax, by simpa [wStar] using hzStar,
    by simpa [wStar] using deriv_utilityInv hu hlam⟩, fun w ⟨hw, hwmax, _, _⟩ ↦ ?_⟩
  exact (isMaxOn_directProsumerNetPayoff_iff hu hlam hw).1 hwmax

/-- Positive/negative-part split `x* = max w 0`, `d* = max (-w) 0` recovers `w` with at most one
nonzero component. -/
theorem posPart_sub_negPart (w : ℝ) :
    max w 0 - max (-w) 0 = w ∧ 0 ≤ max w 0 ∧ 0 ≤ max (-w) 0 ∧ (max w 0 = 0 ∨ max (-w) 0 = 0) := by
  refine ⟨?_, le_max_right _ _, le_max_right _ _, ?_⟩ <;>
    rcases le_total w 0 with hw | hw
  · simp [max_eq_right hw, max_eq_left (neg_nonneg.2 hw)]
  · simp [max_eq_left hw, max_eq_right (neg_nonpos.2 hw)]
  · exact Or.inl (max_eq_right hw)
  · exact Or.inr (max_eq_right (neg_nonpos.2 hw))

/-- Generator payoff in the direct participation model. -/
def directGeneratorPayoff (lam : ℝ) (c : ℝ → ℝ) (y : ℝ) : ℝ :=
  lam * y - c y

theorem directGeneratorPayoff_def (lam : ℝ) (c : ℝ → ℝ) (y : ℝ) :
    directGeneratorPayoff lam c y = lam * y - c y := rfl

/-- Characterization of maximizers of `y ↦ lam * y - c y` on `[yLo, yHi]` for `0 < lam`. -/
theorem isMaxOn_directGeneratorPayoff_iff {yLo yHi : ℝ} {c : ℝ → ℝ}
    (hc : IsGeneratorCost yLo yHi c) {lam y : ℝ} (hlam : 0 < lam) (hy : y ∈ Icc yLo yHi) :
    IsMaxOn (directGeneratorPayoff lam c) (Icc yLo yHi) y ↔ y = costInv c yLo yHi lam := by
  let yStar : ℝ := costInv c yLo yHi lam
  have hyStar : yStar ∈ Ioo yLo yHi := costInv_mem hc hlam
  have hdyStar : deriv c yStar = lam := deriv_costInv hc hlam
  have hstrict : ∀ v ∈ Icc yLo yHi, v ≠ yStar →
      directGeneratorPayoff lam c v < directGeneratorPayoff lam c yStar := by
    intro v hv hne
    have hd_c : HasDerivAt c lam yStar := hdyStar ▸ (hc.differentiableAt hyStar).hasDerivAt
    have htan : c yStar + lam * (v - yStar) < c v := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hslope := hc.strictConvexOn.slope_lt_of_hasDerivAt hv
          (Ioo_subset_Icc_self hyStar) hlt hd_c
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hlt)] at hslope
        linarith
      · have hslope := hc.strictConvexOn.lt_slope_of_hasDerivAt
          (Ioo_subset_Icc_self hyStar) hv hgt hd_c
        rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hgt)] at hslope
        linarith
    simp only [directGeneratorPayoff]
    linarith
  constructor
  · intro hmax
    by_contra hne
    exact absurd (hmax (Ioo_subset_Icc_self hyStar)) (not_le_of_gt (hstrict y hy hne))
  · rintro rfl v hv
    rcases eq_or_ne v yStar with rfl | hne
    · exact le_rfl
    · exact (hstrict v hv hne).le

/-- At any nonpositive wholesale price `lam ≤ 0`, the unique maximizer of the direct generator
payoff on `[yLo, yHi]` lies at the lower boundary `yLo`. -/
theorem isMaxOn_directGeneratorPayoff_of_nonpos {yLo yHi : ℝ} {c : ℝ → ℝ}
    (hc : IsGeneratorCost yLo yHi c) {lam y : ℝ} (hlam : lam ≤ 0)
    (hy : y ∈ Icc yLo yHi) :
    IsMaxOn (directGeneratorPayoff lam c) (Icc yLo yHi) y ↔ y = yLo := by
  have hyLo : yLo ∈ Icc yLo yHi := ⟨le_rfl, hc.lt.le⟩
  have hstrict : ∀ v ∈ Icc yLo yHi, v ≠ yLo →
      directGeneratorPayoff lam c v < directGeneratorPayoff lam c yLo := by
    intro v hv hne
    have hlt : yLo < v := lt_of_le_of_ne hv.1 hne.symm
    have hc_lt : c yLo < c v := hc.strictMonoOn hyLo hv hlt
    have hlam_le : lam * v ≤ lam * yLo := mul_le_mul_of_nonpos_left hlt.le hlam
    simp only [directGeneratorPayoff]
    linarith
  constructor
  · intro hmax
    by_contra hne
    exact absurd (hmax hyLo) (not_le_of_gt (hstrict y hy hne))
  · intro hy_eq v hv
    rw [hy_eq]
    rcases eq_or_ne v yLo with rfl | hne
    · exact le_rfl
    · exact (hstrict v hv hne).le

/-- Under generator cost regularity and positive price `lam > 0`, there exists a unique optimal
dispatch `y* ∈ [yLo, yHi]` maximizing `directGeneratorPayoff lam c`, and it lies in `(yLo, yHi)`
and satisfies `deriv c y* = lam`. -/
theorem existsUnique_directGeneratorOpt {yLo yHi : ℝ} {c : ℝ → ℝ} (hc : IsGeneratorCost yLo yHi c)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! yStar : ℝ, yStar ∈ Icc yLo yHi ∧ IsMaxOn (directGeneratorPayoff lam c) (Icc yLo yHi) yStar ∧
      yStar ∈ Ioo yLo yHi ∧ deriv c yStar = lam := by
  let yStar : ℝ := costInv c yLo yHi lam
  have hyStar : yStar ∈ Ioo yLo yHi := costInv_mem hc hlam
  have hyIcc : yStar ∈ Icc yLo yHi := Ioo_subset_Icc_self hyStar
  have hmax : IsMaxOn (directGeneratorPayoff lam c) (Icc yLo yHi) yStar :=
    (isMaxOn_directGeneratorPayoff_iff hc hlam hyIcc).2 rfl
  refine ⟨yStar, ⟨hyIcc, hmax, hyStar, deriv_costInv hc hlam⟩, fun y ⟨hy, hymax, _, _⟩ ↦ ?_⟩
  exact (isMaxOn_directGeneratorPayoff_iff hc hlam hy).1 hymax

end DirectAgents

end Papers.arxiv_2103_14254
