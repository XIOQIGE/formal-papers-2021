module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhumengmeng Jin, James P. Hobert, "On the
   convergence rate of the "out-of-order" block Gibbs sampler", arXiv:2110.14611,
   https://arxiv.org/abs/2110.14611. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.GeometricErgodicity
public import Papers.arxiv_2110_14611.TotalVariationBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Equivalence of Geometric Ergodicity and Convergence Rates

This module formalizes Proposition 2 of Jin and Hobert (2021, `arXiv:2110.14611`, Section 2),
proving that the valid block Gibbs sampler $\tilde{\Gamma}$ (with kernel $K$ and invariant
distribution $\Pi$) and the invalid out-of-order block Gibbs sampler $\Gamma^*$ (with kernel $K^*$
and invariant distribution $\Pi^*$) have the exact same set of candidate geometric decay bases,
so either both chains are geometrically ergodic with the exact same geometric convergence rate
$\rho_*$, or neither chain is geometrically ergodic. Together with $K^\dagger$, $K_{XY}$, and
$K_Z$, all five Markov chains share the same geometric convergence rate.

## Main declarations

- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.geometricRateSet_outOfOrder_subset_marginalZ`:
  rate-set inclusion $K^* \subseteq K_Z$ (first half of Proposition 2).
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.geometricRateSet_marginalXY_subset_outOfOrder`:
  rate-set inclusion $K_{XY} \subseteq K^*$ (second half of Proposition 2).
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.geometricRateSet_blockGibbs_eq_outOfOrder`:
  exact equality of geometric rate sets for $K$ and $K^*$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.isGeometricallyErgodic_blockGibbs_iff_outOfOrder`:
  $\tilde{\Gamma}$ is geometrically ergodic iff $\Gamma^*$ is geometrically ergodic.
- `ThreeBlockGibbsModel.geometricConvergenceRate_blockGibbs_eq_outOfOrder`:
  equality of geometric convergence rates $\rho_*(K) = \rho_*(K^*)$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.outOfOrder_convergence_dichotomy`:
  dichotomy of Proposition 2 (items (i) and (ii)).
- `Papers.arxiv_2110_14611.correlatedBoolModel_isGeometricallyErgodic`: instantiation on
  `correlatedBoolModel` showing both $K$ and $K^*$ are geometrically ergodic with rate $0$ while
  $\Pi^* \ne \Pi$.

## Source correspondence

- Zhumengmeng Jin and James P. Hobert, "On the convergence rate of the ``out-of-order'' block
  Gibbs sampler", `arXiv:2110.14611` (2021), Section 2, Proposition 2.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2110_14611

public section

section RateTransfer

private lemma mem_geometricRateSet_of_succ_bound_pos {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (π : Measure E) [IsProbabilityMeasure π]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ 1) {M' : E → ℝ≥0∞} (hM' : Measurable M')
    (hM'int : ∫⁻ u, M' u ∂π < ∞)
    (hsucc : ∀ (m : ℕ) (u : E), etvDist ((κ ^ (m + 1)) u) π ≤ M' u * ENNReal.ofReal (ρ ^ m)) :
    ρ ∈ κ.geometricRateSet π := by
  refine ⟨hρ_pos.le, hρ1, fun u ↦ 2 + ENNReal.ofReal ρ⁻¹ * M' u,
    measurable_const.add (hM'.const_mul _), ?_, ?_⟩
  · rw [lintegral_add_left measurable_const, lintegral_const_mul _ hM', lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM'int⟩
  · intro n u
    cases n with
    | zero =>
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply, ENNReal.ofReal_one, mul_one]
      calc etvDist (Measure.dirac u) π
          ≤ (Measure.dirac u) Set.univ + π Set.univ := etvDist_le_add
        _ = 2 := by simp [measure_univ]; norm_num
        _ ≤ 2 + ENNReal.ofReal ρ⁻¹ * M' u := le_self_add
    | succ m =>
      calc etvDist ((κ ^ (m + 1)) u) π
          ≤ M' u * ENNReal.ofReal (ρ ^ m) := hsucc m u
        _ = (ENNReal.ofReal ρ⁻¹ * M' u) * ENNReal.ofReal (ρ ^ (m + 1)) := by
              rw [pow_succ', ENNReal.ofReal_mul hρ_pos.le, ← mul_assoc,
                mul_comm (ENNReal.ofReal ρ⁻¹), mul_assoc (M' u),
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hρ_pos.le),
                inv_mul_cancel₀ hρ_pos.ne', ENNReal.ofReal_one, mul_one]
        _ ≤ (2 + ENNReal.ofReal ρ⁻¹ * M' u) * ENNReal.ofReal (ρ ^ (m + 1)) := by
              gcongr
              exact le_add_self

private lemma geometricConvergenceRate_le_of_pos_subset {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] (κ₁ : Kernel E₁ E₁) [IsMarkovKernel κ₁] (π₁ : Measure E₁)
    [IsProbabilityMeasure π₁] (κ₂ : Kernel E₂ E₂) (π₂ : Measure E₂)
    (hsub : ∀ {ρ : ℝ}, 0 < ρ → ρ ∈ κ₁.geometricRateSet π₁ → ρ ∈ κ₂.geometricRateSet π₂) :
    κ₂.geometricConvergenceRate π₂ ≤ κ₁.geometricConvergenceRate π₁ := by
  refine le_csInf (Kernel.geometricRateSet_nonempty κ₁ π₁) fun ρ hρ ↦ ?_
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · obtain ⟨_, _, M, hM, hMint, hbound⟩ := hρ
    have hpos : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ε ∈ κ₂.geometricRateSet π₂ := by
      intro ε hε0 hε1
      refine hsub hε0 ⟨hε0.le, hε1, M, hM, hMint, fun n u ↦ (hbound n u).trans ?_⟩
      gcongr
    have hne2 : (κ₂.geometricRateSet π₂).Nonempty := ⟨1, hpos zero_lt_one le_rfl⟩
    have hbdd2 : BddBelow (κ₂.geometricRateSet π₂) := ⟨0, fun r hr ↦ hr.1⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := min (δ / 2) 1
    have hε0 : 0 < ε := lt_min (half_pos hδ) zero_lt_one
    have hε1 : ε ≤ 1 := min_le_right _ _
    calc κ₂.geometricConvergenceRate π₂
        ≤ ε := csInf_le hbdd2 (hpos hε0 hε1)
      _ ≤ δ / 2 := min_le_left _ _
      _ ≤ 0 + δ := by linarith
  · have hbdd2 : BddBelow (κ₂.geometricRateSet π₂) := ⟨0, fun r hr ↦ hr.1⟩
    exact csInf_le hbdd2 (hsub hρ_pos hρ)

namespace ThreeBlockGibbsModel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (M : ThreeBlockGibbsModel X Y Z)

private lemma measurable_lintegral_comp {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    (g : α → β) (hg : Measurable g) {f : α → γ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ ∫⁻ c, f a c ∂(κ (g a)) := by
  have h1 : (fun a ↦ ∫⁻ c, f a c ∂(κ (g a))) =
      fun a ↦ ∫⁻ c, f a c ∂((κ.comap g hg) a) := by
    ext a; simp
  rw [h1]
  exact hf.lintegral_kernel_prod_right

/-- Conditional distribution `Π_{Y|Z}(dy | z)` obtained by marginalizing `Π_{XY|Z}(dx, dy | z)`
onto `Y`. -/
private noncomputable def condYGivenZ : Kernel Z Y :=
  M.condXYGivenZ.map Prod.snd

private instance : IsMarkovKernel (condYGivenZ M) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

private lemma lintegral_condYGivenZ (z : Z) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(condYGivenZ M z) = ∫⁻ xy, f xy.2 ∂(M.condXYGivenZ z) := by
  rw [condYGivenZ, Kernel.map_apply _ measurable_snd, lintegral_map (f := f) hf measurable_snd]

private lemma disintegrate_yz_z :
    (M.marginalZ ⊗ₘ condYGivenZ M).map Prod.swap = M.marginalYZ := by
  refine Measure.ext fun s hs ↦ ?_
  let ind : Y × Z → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  rw [Measure.map_apply measurable_swap hs, ← lintegral_indicator_one (hs.preimage measurable_swap)]
  have heq : ∀ p : Z × Y, (Prod.swap ⁻¹' s).indicator 1 p = ind p.swap := fun _ ↦ rfl
  simp_rw [heq]
  rw [Measure.lintegral_compProd (f := fun p : Z × Y ↦ ind p.swap) (by fun_prop)]
  have h_inner : ∀ z : Z, ∫⁻ y : Y, ind (y, z) ∂(condYGivenZ M z) =
      ∫⁻ xy : X × Y, ind (xy.2, z) ∂(M.condXYGivenZ z) :=
    fun z ↦ lintegral_condYGivenZ M z (f := fun y : Y ↦ ind (y, z)) (by fun_prop)
  simp_rw [Prod.swap_prod_mk, h_inner]
  have hz : (M.marginalZ ⊗ₘ M.condXYGivenZ).map (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1)) =
      M.joint := M.disintegrate_xy_z
  rw [← Measure.lintegral_compProd
      (f := fun p : Z × (X × Y) ↦ ind (p.2.2, p.1)) (by fun_prop)]
  calc ∫⁻ p : Z × (X × Y), ind (p.2.2, p.1) ∂(M.marginalZ ⊗ₘ M.condXYGivenZ)
      = ∫⁻ p : X × Y × Z, ind (projYZ p)
          ∂((M.marginalZ ⊗ₘ M.condXYGivenZ).map
            (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1))) := by
          rw [lintegral_map (f := fun p : X × Y × Z ↦ ind (projYZ p)) (by fun_prop) (by fun_prop)]
          rfl
    _ = ∫⁻ p : X × Y × Z, ind (projYZ p) ∂M.joint := by rw [hz]
    _ = ∫⁻ yz : Y × Z, ind yz ∂M.marginalYZ := by
          rw [M.marginalYZ_def, lintegral_map (f := ind) hind measurable_projYZ]
    _ = M.marginalYZ s := lintegral_indicator_one hs

/-- First half of Proposition 2 (Jin & Hobert, 2021): every positive candidate geometric decay
rate `ρ > 0` of `K^*` with respect to `Π^*` is also a candidate geometric decay rate of `K_Z`
with respect to `Π_Z`. -/
theorem geometricRateSet_outOfOrder_subset_marginalZ
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ρ ∈ M.outOfOrderKernel.geometricRateSet M.twistedJointYZX) :
    ρ ∈ M.marginalZKernel.geometricRateSet M.marginalZ := by
  obtain ⟨_, hρ1, M₁, hM₁, hM₁int, hbound⟩ := hρ
  let M'₁ : Z → ℝ≥0∞ := fun z ↦
    ∫⁻ y, ∫⁻ x, M₁ (y, z, x) ∂(M.condXGivenZ z) ∂(condYGivenZ M z)
  have hF : Measurable (fun yz : Y × Z ↦ ∫⁻ x, M₁ (yz.1, yz.2, x) ∂(M.condXGivenZ yz.2)) :=
    measurable_lintegral_comp M.condXGivenZ Prod.snd measurable_snd
      (f := fun (yz : Y × Z) (x : X) ↦ M₁ (yz.1, yz.2, x)) (by fun_prop)
  have hM'₁ : Measurable M'₁ :=
    measurable_lintegral_comp (condYGivenZ M) id measurable_id
      (f := fun (z : Z) (y : Y) ↦ ∫⁻ x, M₁ (y, z, x) ∂(M.condXGivenZ z))
      (hF.comp (by fun_prop : Measurable fun p : Z × Y ↦ (p.2, p.1)))
  have hM'₁int : ∫⁻ z, M'₁ z ∂M.marginalZ < ∞ := by
    have h1 : M.twistedJointYZX =
        (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
          (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2)) := by
      rw [M.twistedJointYZX_def, M.twistedJoint_def, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hyz : (M.marginalZ ⊗ₘ condYGivenZ M).map Prod.swap = M.marginalYZ := disintegrate_yz_z M
    calc ∫⁻ z, M'₁ z ∂M.marginalZ
        = ∫⁻ zy : Z × Y, ∫⁻ x, M₁ (zy.2, zy.1, x) ∂(M.condXGivenZ zy.1)
            ∂(M.marginalZ ⊗ₘ condYGivenZ M) := by
            rw [Measure.lintegral_compProd
              (f := fun zy : Z × Y ↦ ∫⁻ x, M₁ (zy.2, zy.1, x) ∂(M.condXGivenZ zy.1))
              (hF.comp measurable_swap)]
      _ = ∫⁻ yz : Y × Z, ∫⁻ x, M₁ (yz.1, yz.2, x) ∂(M.condXGivenZ yz.2)
            ∂((M.marginalZ ⊗ₘ condYGivenZ M).map Prod.swap) := by
            rw [lintegral_map (f := fun yz : Y × Z ↦ ∫⁻ x, M₁ (yz.1, yz.2, x) ∂(M.condXGivenZ yz.2))
              hF measurable_swap]
            rfl
      _ = ∫⁻ yz : Y × Z, ∫⁻ x, M₁ (yz.1, yz.2, x) ∂(M.condXGivenZ yz.2) ∂M.marginalYZ := by
            rw [hyz]
      _ = ∫⁻ p : (Y × Z) × X, M₁ (p.1.1, p.1.2, p.2)
            ∂(M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)) := by
            rw [Measure.lintegral_compProd
              (f := fun p : (Y × Z) × X ↦ M₁ (p.1.1, p.1.2, p.2)) (by fun_prop)]
            simp only [Kernel.comap_apply]
      _ = ∫⁻ q : Y × Z × X, M₁ q ∂M.twistedJointYZX := by
            rw [h1, lintegral_map (f := M₁) hM₁ (by fun_prop)]
      _ < ∞ := hM₁int
  refine mem_geometricRateSet_of_succ_bound_pos M.marginalZKernel M.marginalZ hρ_pos hρ1 hM'₁
    hM'₁int ?_
  intro m z
  have h_pt : ∀ y : Y, etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ ≤
      (∫⁻ x, M₁ (y, z, x) ∂(M.condXGivenZ z)) * ENNReal.ofReal (ρ ^ m) := by
    intro y
    calc etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ
        ≤ ∫⁻ x, etvDist ((M.outOfOrderKernel ^ m) (y, z, x)) M.twistedJointYZX
            ∂(M.condXGivenZ z) :=
            M.etvDist_marginalZKernel_pow_le_lintegral m y z
      _ ≤ ∫⁻ x, M₁ (y, z, x) * ENNReal.ofReal (ρ ^ m) ∂(M.condXGivenZ z) :=
            lintegral_mono fun x ↦ hbound m (y, z, x)
      _ = (∫⁻ x, M₁ (y, z, x) ∂(M.condXGivenZ z)) * ENNReal.ofReal (ρ ^ m) :=
            lintegral_mul_const _ (by fun_prop)
  calc etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ
      = ∫⁻ y, etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ ∂(condYGivenZ M z) := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, (∫⁻ x, M₁ (y, z, x) ∂(M.condXGivenZ z)) * ENNReal.ofReal (ρ ^ m)
          ∂(condYGivenZ M z) :=
          lintegral_mono h_pt
    _ = M'₁ z * ENNReal.ofReal (ρ ^ m) :=
          lintegral_mul_const _ (hF.comp (by fun_prop : Measurable fun y : Y ↦ (y, z)))

/-- Every positive candidate geometric decay rate `ρ > 0` of `K_Z` with respect to `Π_Z` is also
a candidate geometric decay rate of `K` with respect to `Π`. -/
theorem geometricRateSet_marginalZ_subset_blockGibbs {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ρ ∈ M.marginalZKernel.geometricRateSet M.marginalZ) :
    ρ ∈ M.blockGibbsKernel.geometricRateSet M.joint := by
  obtain ⟨_, hρ1, M_Z, hMZ, hMZint, hbound⟩ := hρ
  let M' : X × Y × Z → ℝ≥0∞ := fun p ↦ M_Z p.2.2
  have hM' : Measurable M' := hMZ.comp measurable_projZ
  have hM'int : ∫⁻ p, M' p ∂M.joint < ∞ := by
    rw [M.marginalZ_def, lintegral_map (f := M_Z) hMZ measurable_projZ] at hMZint
    exact hMZint
  refine mem_geometricRateSet_of_succ_bound_pos M.blockGibbsKernel M.joint hρ_pos hρ1 hM'
    hM'int ?_
  intro m p
  exact (M.etvDist_blockGibbsKernel_pow_le_marginalZKernel m p.1 p.2.1 p.2.2).trans
    (hbound m p.2.2)

/-- Two-step coupling kernel `X × Y × Z ⇢ X × Y` mapping `(x', y', z')` to `Π_{XY|Z}(· | z')`. -/
private noncomputable def xyzToXYKernel : Kernel (X × Y × Z) (X × Y) :=
  M.condXYGivenZ.comap projZ measurable_projZ

private instance : IsMarkovKernel (xyzToXYKernel M) := by
  unfold xyzToXYKernel; infer_instance

private lemma marginalXYKernel_comp_xyzToXYKernel :
    M.marginalXYKernel ∘ₖ xyzToXYKernel M = xyzToXYKernel M ∘ₖ M.blockGibbsKernel := by
  ext p s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    xyzToXYKernel, Kernel.comap_apply,
    M.lintegral_blockGibbsKernel p (Kernel.measurable_coe _ hs)]
  congr 1 with xy
  rw [M.marginalXYKernel_def, Kernel.comp_apply' _ _ _ hs]
  rfl

private lemma xyzToXYKernel_comp_joint :
    xyzToXYKernel M ∘ₘ M.joint = M.marginalXY := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← M.condXYGivenZ_comp_marginalZ,
    Measure.bind_apply hs (Kernel.aemeasurable _), M.marginalZ_def,
    lintegral_map (f := fun z : Z ↦ M.condXYGivenZ z s) (Kernel.measurable_coe _ hs)
      measurable_projZ]
  rfl

private lemma kernel_pow_succ_apply {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (m : ℕ) (x : α) :
    (κ ^ (m + 1)) x = (κ ^ m) ∘ₘ (κ x) := by
  have h : κ ^ (m + 1) = (κ ^ m) ∘ₖ κ := by rw [pow_succ]; rfl
  rw [h]
  exact Kernel.comp_apply (η := κ ^ m) (κ := κ) x

private lemma kernel_pow_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : Kernel β α) (η : Kernel β β) (κ : Kernel α α)
    [IsMarkovKernel e] [IsMarkovKernel η] [IsMarkovKernel κ]
    (h : κ ∘ₖ e = e ∘ₖ η) : ∀ m : ℕ, (κ ^ m) ∘ₖ e = e ∘ₖ (η ^ m)
  | 0 => by simp only [pow_zero, Kernel.one_def, Kernel.id_comp, Kernel.comp_id]
  | m + 1 => by
      calc (κ ^ (m + 1)) ∘ₖ e
          = ((κ ^ m) ∘ₖ κ) ∘ₖ e := by rw [pow_succ]; rfl
        _ = (κ ^ m) ∘ₖ (κ ∘ₖ e) := Kernel.comp_assoc _ _ _
        _ = (κ ^ m) ∘ₖ (e ∘ₖ η) := by rw [h]
        _ = ((κ ^ m) ∘ₖ e) ∘ₖ η := (Kernel.comp_assoc _ _ _).symm
        _ = (e ∘ₖ (η ^ m)) ∘ₖ η := by rw [kernel_pow_comp e η κ h m]
        _ = e ∘ₖ ((η ^ m) ∘ₖ η) := Kernel.comp_assoc _ _ _
        _ = e ∘ₖ (η ^ (m + 1)) := by congr 1

private lemma kernel_pow_comp_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : Kernel β α) (η : Kernel β β) (κ : Kernel α α)
    [IsMarkovKernel e] [IsMarkovKernel η] [IsMarkovKernel κ]
    (h : κ ∘ₖ e = e ∘ₖ η) (m : ℕ) (b : β) :
    (κ ^ m) ∘ₘ (e b) = e ∘ₘ ((η ^ m) b) := by
  rw [← Kernel.comp_apply, kernel_pow_comp e η κ h m, Kernel.comp_apply]

/-- Every positive candidate geometric decay rate `ρ > 0` of `K` with respect to `Π` is also a
candidate geometric decay rate of `K_{XY}` with respect to `Π_{XY}`. -/
theorem geometricRateSet_blockGibbs_subset_marginalXY
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ρ ∈ M.blockGibbsKernel.geometricRateSet M.joint) :
    ρ ∈ M.marginalXYKernel.geometricRateSet M.marginalXY := by
  obtain ⟨_, hρ1, M_K, hMK, hMKint, hbound⟩ := hρ
  let M' : X × Y → ℝ≥0∞ := fun xy ↦ ∫⁻ z, M_K (xy.1, xy.2, z) ∂(M.condZGivenXY xy)
  have hM' : Measurable M' :=
    measurable_lintegral_comp M.condZGivenXY id measurable_id
      (f := fun (xy : X × Y) (z : Z) ↦ M_K (xy.1, xy.2, z)) (by fun_prop)
  have hM'int : ∫⁻ xy, M' xy ∂M.marginalXY < ∞ := by
    have hz : (M.marginalXY ⊗ₘ M.condZGivenXY).map (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2)) =
        M.joint := M.disintegrate_z_xy
    calc ∫⁻ xy, M' xy ∂M.marginalXY
        = ∫⁻ p : (X × Y) × Z, M_K (p.1.1, p.1.2, p.2) ∂(M.marginalXY ⊗ₘ M.condZGivenXY) := by
            rw [Measure.lintegral_compProd
              (f := fun p : (X × Y) × Z ↦ M_K (p.1.1, p.1.2, p.2)) (by fun_prop)]
      _ = ∫⁻ p : X × Y × Z, M_K p
            ∂((M.marginalXY ⊗ₘ M.condZGivenXY).map
              (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))) := by
            rw [lintegral_map (f := M_K) hMK (by fun_prop)]
      _ = ∫⁻ p : X × Y × Z, M_K p ∂M.joint := by rw [hz]
      _ < ∞ := hMKint
  refine mem_geometricRateSet_of_succ_bound_pos M.marginalXYKernel M.marginalXY hρ_pos hρ1 hM'
    hM'int ?_
  intro m xy
  let μ_xy : Measure (X × Y × Z) := (M.condZGivenXY xy).map (fun z ↦ (xy.1, xy.2, z))
  have : IsProbabilityMeasure μ_xy :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp [measure_univ]⟩
  have : IsProbabilityMeasure ((M.blockGibbsKernel ^ m) ∘ₘ μ_xy) := inferInstance
  have hbase : xyzToXYKernel M ∘ₘ μ_xy = M.marginalXYKernel xy := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (f := fun p : X × Y × Z ↦ xyzToXYKernel M p s)
        (Kernel.measurable_coe _ hs) (by fun_prop),
      M.marginalXYKernel_def, Kernel.comp_apply' _ _ _ hs]
    rfl
  have hrepr : (M.marginalXYKernel ^ (m + 1)) xy =
      xyzToXYKernel M ∘ₘ ((M.blockGibbsKernel ^ m) ∘ₘ μ_xy) := by
    calc (M.marginalXYKernel ^ (m + 1)) xy
        = (M.marginalXYKernel ^ m) ∘ₘ (M.marginalXYKernel xy) := kernel_pow_succ_apply _ m xy
      _ = (M.marginalXYKernel ^ m) ∘ₘ (xyzToXYKernel M ∘ₘ μ_xy) := by rw [hbase]
      _ = ((M.marginalXYKernel ^ m) ∘ₖ xyzToXYKernel M) ∘ₘ μ_xy := Measure.comp_assoc
      _ = (xyzToXYKernel M ∘ₖ (M.blockGibbsKernel ^ m)) ∘ₘ μ_xy := by
            rw [kernel_pow_comp (xyzToXYKernel M) M.blockGibbsKernel M.marginalXYKernel
              (marginalXYKernel_comp_xyzToXYKernel M) m]
      _ = xyzToXYKernel M ∘ₘ ((M.blockGibbsKernel ^ m) ∘ₘ μ_xy) := (Measure.comp_assoc).symm
  calc etvDist ((M.marginalXYKernel ^ (m + 1)) xy) M.marginalXY
      = etvDist (xyzToXYKernel M ∘ₘ ((M.blockGibbsKernel ^ m) ∘ₘ μ_xy))
          (xyzToXYKernel M ∘ₘ M.joint) := by rw [hrepr, xyzToXYKernel_comp_joint M]
    _ ≤ etvDist ((M.blockGibbsKernel ^ m) ∘ₘ μ_xy) M.joint :=
          etvDist_comp_le (xyzToXYKernel M) (by simp [measure_univ])
    _ ≤ ∫⁻ p, etvDist ((M.blockGibbsKernel ^ m) p) M.joint ∂μ_xy :=
          etvDist_comp_le_lintegral_etvDist (M.blockGibbsKernel ^ m) μ_xy M.joint
    _ = ∫⁻ z, etvDist ((M.blockGibbsKernel ^ m) (xy.1, xy.2, z)) M.joint
          ∂(M.condZGivenXY xy) := by
          rw [lintegral_map
            (f := fun p : X × Y × Z ↦ etvDist ((M.blockGibbsKernel ^ m) p) M.joint)
            (measurable_etvDist_kernel (M.blockGibbsKernel ^ m) M.joint) (by fun_prop)]
    _ ≤ ∫⁻ z, M_K (xy.1, xy.2, z) * ENNReal.ofReal (ρ ^ m) ∂(M.condZGivenXY xy) :=
          lintegral_mono fun z ↦ hbound m (xy.1, xy.2, z)
    _ = M' xy * ENNReal.ofReal (ρ ^ m) := lintegral_mul_const _ (by fun_prop)

/-- Second half of Proposition 2 (Jin & Hobert, 2021): every positive candidate geometric decay
rate `ρ > 0` of `K_{XY}` with respect to `Π_{XY}` is also a candidate geometric decay rate of
`K^*` with respect to `Π^*`. -/
theorem geometricRateSet_marginalXY_subset_outOfOrder
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : ρ ∈ M.marginalXYKernel.geometricRateSet M.marginalXY) :
    ρ ∈ M.outOfOrderKernel.geometricRateSet M.twistedJointYZX := by
  obtain ⟨_, hρ1, M₂, hM₂, hM₂int, hbound⟩ := hρ
  let M'₂ : Y × Z × X → ℝ≥0∞ := fun q ↦ ∫⁻ y', M₂ (q.2.2, y') ∂(M.condYGivenXZ (q.2.2, q.2.1))
  have hM'₂ : Measurable M'₂ :=
    measurable_lintegral_comp M.condYGivenXZ
      (fun q : Y × Z × X ↦ (q.2.2, q.2.1)) (by fun_prop)
      (f := fun (q : Y × Z × X) (y' : Y) ↦ M₂ (q.2.2, y')) (by fun_prop)
  have hM'₂int : ∫⁻ q, M'₂ q ∂M.twistedJointYZX < ∞ := by
    have h1 : M.twistedJointYZX =
        (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
          (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2)) := by
      rw [M.twistedJointYZX_def, M.twistedJoint_def, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    let h : X × Z → ℝ≥0∞ := fun xz ↦ ∫⁻ y', M₂ (xz.1, y') ∂(M.condYGivenXZ xz)
    have hh : Measurable h :=
      measurable_lintegral_comp M.condYGivenXZ id measurable_id
        (f := fun (xz : X × Z) (y' : Y) ↦ M₂ (xz.1, y')) (by fun_prop)
    have hh_z : Measurable (fun z : Z ↦ ∫⁻ x, h (x, z) ∂(M.condXGivenZ z)) :=
      (by unfold Function.uncurry; fun_prop :
        Measurable (Function.uncurry fun (z : Z) (x : X) ↦ h (x, z))).lintegral_kernel_prod_right
    have hsnd : M.marginalYZ.map Prod.snd = M.marginalZ := by
      rw [M.marginalYZ_def, Measure.map_map measurable_snd measurable_projYZ]; rfl
    have hxz : (M.marginalZ ⊗ₘ M.condXGivenZ).map Prod.swap = M.marginalXZ := M.disintegrate_xz
    have hy : (M.marginalXZ ⊗ₘ M.condYGivenXZ).map
        (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) = M.joint := M.disintegrate_y_xz
    calc ∫⁻ q, M'₂ q ∂M.twistedJointYZX
        = ∫⁻ p : (Y × Z) × X, h (p.2, p.1.2)
            ∂(M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)) := by
            rw [h1, lintegral_map (f := M'₂) hM'₂ (by fun_prop)]
      _ = ∫⁻ z : Z, ∫⁻ x, h (x, z) ∂(M.condXGivenZ z) ∂M.marginalZ := by
            rw [Measure.lintegral_compProd
              (f := fun p : (Y × Z) × X ↦ h (p.2, p.1.2)) (by fun_prop)]
            simp only [Kernel.comap_apply]
            rw [← hsnd, lintegral_map (f := fun z : Z ↦ ∫⁻ x, h (x, z) ∂(M.condXGivenZ z))
              hh_z measurable_snd]
      _ = ∫⁻ xz : X × Z, h xz ∂M.marginalXZ := by
            rw [← Measure.lintegral_compProd (f := fun zx : Z × X ↦ h (zx.2, zx.1)) (by fun_prop),
              ← hxz, lintegral_map (f := h) hh measurable_swap]
            rfl
      _ = ∫⁻ p : (X × Z) × Y, M₂ (p.1.1, p.2) ∂(M.marginalXZ ⊗ₘ M.condYGivenXZ) := by
            rw [Measure.lintegral_compProd
              (f := fun p : (X × Z) × Y ↦ M₂ (p.1.1, p.2)) (by fun_prop)]
      _ = ∫⁻ p : X × Y × Z, M₂ (projXY p)
            ∂((M.marginalXZ ⊗ₘ M.condYGivenXZ).map
              (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2))) := by
            rw [lintegral_map (f := fun p : X × Y × Z ↦ M₂ (projXY p)) (by fun_prop) (by fun_prop)]
            rfl
      _ = ∫⁻ p : X × Y × Z, M₂ (projXY p) ∂M.joint := by rw [hy]
      _ = ∫⁻ xy : X × Y, M₂ xy ∂M.marginalXY := by
            rw [M.marginalXY_def, lintegral_map (f := M₂) hM₂ measurable_projXY]
      _ < ∞ := hM₂int
  refine mem_geometricRateSet_of_succ_bound_pos M.outOfOrderKernel M.twistedJointYZX hρ_pos hρ1
    hM'₂ hM'₂int ?_
  intro m q
  calc etvDist ((M.outOfOrderKernel ^ (m + 1)) q) M.twistedJointYZX
      ≤ ∫⁻ y', etvDist ((M.marginalXYKernel ^ m) (q.2.2, y')) M.marginalXY
          ∂(M.condYGivenXZ (q.2.2, q.2.1)) :=
          M.etvDist_outOfOrderKernel_pow_le_lintegral m q.1 q.2.1 q.2.2
    _ ≤ ∫⁻ y', M₂ (q.2.2, y') * ENNReal.ofReal (ρ ^ m) ∂(M.condYGivenXZ (q.2.2, q.2.1)) :=
          lintegral_mono fun y' ↦ hbound m (q.2.2, y')
    _ = M'₂ q * ENNReal.ofReal (ρ ^ m) := lintegral_mul_const _ (by fun_prop)

/-- Equality of positive candidate geometric decay rate sets between the valid block Gibbs
sampler `K` and the invalid out-of-order block Gibbs sampler `K^*`. -/
theorem geometricRateSet_blockGibbs_eq_outOfOrder
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    M.blockGibbsKernel.geometricRateSet M.joint \ {0} =
      M.outOfOrderKernel.geometricRateSet M.twistedJointYZX \ {0} := by
  ext ρ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hρ, h0⟩ ↦ ?_, fun ⟨hρ, h0⟩ ↦ ?_⟩
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm h0)
    exact ⟨M.geometricRateSet_marginalXY_subset_outOfOrder hpos
      (M.geometricRateSet_blockGibbs_subset_marginalXY hpos hρ), h0⟩
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm h0)
    exact ⟨M.geometricRateSet_marginalZ_subset_blockGibbs hpos
      (M.geometricRateSet_outOfOrder_subset_marginalZ hpos hρ), h0⟩

/-- Equality of positive candidate geometric decay rate sets between `K_{XY}` and `K_Z`. -/
theorem geometricRateSet_marginalXY_eq_marginalZ
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    M.marginalXYKernel.geometricRateSet M.marginalXY \ {0} =
      M.marginalZKernel.geometricRateSet M.marginalZ \ {0} := by
  ext ρ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hρ, h0⟩ ↦ ?_, fun ⟨hρ, h0⟩ ↦ ?_⟩
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm h0)
    exact ⟨M.geometricRateSet_outOfOrder_subset_marginalZ hpos
      (M.geometricRateSet_marginalXY_subset_outOfOrder hpos hρ), h0⟩
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm h0)
    exact ⟨M.geometricRateSet_blockGibbs_subset_marginalXY hpos
      (M.geometricRateSet_marginalZ_subset_blockGibbs hpos hρ), h0⟩

/-- Lifting kernel `X × Y ⇢ Z × X × Y` mapping `(x, y)` to
`Π_{XY|Z}(dx', dy' | z') Π_{Z|XY}(dz' | x, y)`. -/
private noncomputable def xyToZXYKernel : Kernel (X × Y) (Z × X × Y) :=
  (M.condZGivenXY ⊗ₖ (M.condXYGivenZ.comap Prod.snd measurable_snd)).map
    (fun p : Z × (X × Y) ↦ (p.1, p.2.1, p.2.2))

private instance : IsMarkovKernel (xyToZXYKernel M) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma lintegral_xyToZXYKernel (xy : X × Y) {f : Z × X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q', f q' ∂(xyToZXYKernel M xy) =
      ∫⁻ z', ∫⁻ xy', f (z', xy'.1, xy'.2) ∂(M.condXYGivenZ z') ∂(M.condZGivenXY xy) := by
  rw [xyToZXYKernel, Kernel.map_apply _ (by fun_prop), lintegral_map (f := f) hf (by fun_prop),
    Kernel.lintegral_compProd (f := fun a : Z × (X × Y) ↦ f (a.1, a.2.1, a.2.2))
      _ _ _ (by fun_prop)]
  rfl

private lemma reversedBlockGibbsKernel_apply_eq_xyToZXYKernel (q : Z × X × Y) :
    M.reversedBlockGibbsKernel q = xyToZXYKernel M q.2 := by
  refine Measure.ext fun s hs ↦ ?_
  have hind : Measurable (s.indicator (1 : Z × X × Y → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    M.lintegral_reversedBlockGibbsKernel q hind, lintegral_xyToZXYKernel M q.2 hind]

private lemma reversedBlockGibbsKernel_comp_xyToZXYKernel :
    M.reversedBlockGibbsKernel ∘ₖ xyToZXYKernel M = xyToZXYKernel M ∘ₖ M.marginalXYKernel := by
  ext xy s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    lintegral_xyToZXYKernel M xy (Kernel.measurable_coe _ hs)]
  rw [M.marginalXYKernel_def, Kernel.lintegral_comp _ _ _ (Kernel.measurable_coe _ hs)]
  congr 1 with z'
  congr 1 with xy'
  rw [reversedBlockGibbsKernel_apply_eq_xyToZXYKernel M (z', xy'.1, xy'.2)]

private lemma xyToZXYKernel_comp_marginalXY :
    xyToZXYKernel M ∘ₘ M.marginalXY = M.jointZXY := by
  refine Measure.ext fun s hs ↦ ?_
  let ind : Z × X × Y → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  have hev : ∀ xy : X × Y, xyToZXYKernel M xy s = ∫⁻ q', ind q' ∂(xyToZXYKernel M xy) :=
    fun xy ↦ (lintegral_indicator_one hs).symm
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  simp_rw [hev, lintegral_xyToZXYKernel M _ hind]
  have hind2 : Measurable (fun z : Z ↦ ∫⁻ xy', ind (z, xy'.1, xy'.2) ∂(M.condXYGivenZ z)) := by
    fun_prop
  have hxy : (M.marginalZ ⊗ₘ M.condXYGivenZ).map
      (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1)) = M.joint := M.disintegrate_xy_z
  rw [← Measure.lintegral_compProd
      (f := fun p : (X × Y) × Z ↦ ∫⁻ xy', ind (p.2, xy'.1, xy'.2) ∂(M.condXYGivenZ p.2))
      (hind2.comp (by fun_prop)),
    ← lintegral_map (f := fun z : Z ↦ ∫⁻ xy', ind (z, xy'.1, xy'.2) ∂(M.condXYGivenZ z))
      hind2 measurable_snd,
    ← Measure.snd, Measure.snd_compProd M.marginalXY M.condZGivenXY,
    M.condZGivenXY_comp_marginalXY,
    ← Measure.lintegral_compProd (f := fun p : Z × (X × Y) ↦ ind (p.1, p.2.1, p.2.2)) (by fun_prop)]
  calc ∫⁻ p : Z × (X × Y), ind (p.1, p.2.1, p.2.2) ∂(M.marginalZ ⊗ₘ M.condXYGivenZ)
      = ∫⁻ p : X × Y × Z, ind (xyzToZXY p)
          ∂((M.marginalZ ⊗ₘ M.condXYGivenZ).map
            (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1))) := by
          rw [lintegral_map (f := fun p : X × Y × Z ↦ ind (xyzToZXY p)) (by fun_prop) (by fun_prop)]
          rfl
    _ = ∫⁻ p : X × Y × Z, ind (xyzToZXY p) ∂M.joint := by rw [hxy]
    _ = ∫⁻ q : Z × X × Y, ind q ∂M.jointZXY := by
          rw [M.jointZXY_def, lintegral_map (f := ind) hind measurable_xyzToZXY]

private lemma projSnd_comp_reversedBlockGibbsKernel_aux :
    Kernel.deterministic Prod.snd measurable_snd ∘ₖ M.reversedBlockGibbsKernel =
      M.marginalXYKernel ∘ₖ Kernel.deterministic Prod.snd measurable_snd := by
  ext q s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    Kernel.deterministic_apply, lintegral_dirac' _ (Kernel.measurable_coe _ hs),
    M.marginalXYKernel_def, Kernel.comp_apply' _ _ _ hs,
    M.lintegral_reversedBlockGibbsKernel q
      (f := fun q' : Z × X × Y ↦ (Kernel.deterministic Prod.snd measurable_snd q') s)
      (Kernel.measurable_coe _ hs)]
  congr 1 with z'
  simp_rw [Kernel.deterministic_apply' measurable_snd _ hs]
  rw [← lintegral_indicator_one hs]
  rfl

/-- Equality of positive candidate geometric decay rate sets between `K_{XY}` and `K^†`. -/
theorem geometricRateSet_marginalXY_eq_reversedBlockGibbs
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    M.marginalXYKernel.geometricRateSet M.marginalXY \ {0} =
      M.reversedBlockGibbsKernel.geometricRateSet M.jointZXY \ {0} := by
  ext ρ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hρ, h0⟩ ↦ ?_, fun ⟨hρ, h0⟩ ↦ ?_⟩
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm h0)
    obtain ⟨_, hρ1, M₂, hM₂, hM₂int, hbound⟩ := hρ
    let M' : Z × X × Y → ℝ≥0∞ := fun q ↦ M₂ q.2
    have hM' : Measurable M' := hM₂.comp measurable_snd
    have hM'int : ∫⁻ q, M' q ∂M.jointZXY < ∞ := by
      rw [← M.map_snd_jointZXY, lintegral_map (f := M₂) hM₂ measurable_snd] at hM₂int
      exact hM₂int
    refine ⟨mem_geometricRateSet_of_succ_bound_pos M.reversedBlockGibbsKernel M.jointZXY hpos hρ1
      hM' hM'int ?_, h0⟩
    intro m q
    have : IsProbabilityMeasure ((M.marginalXYKernel ^ m) q.2) := inferInstance
    have hrepr : (M.reversedBlockGibbsKernel ^ (m + 1)) q =
        xyToZXYKernel M ∘ₘ ((M.marginalXYKernel ^ m) q.2) := by
      rw [kernel_pow_succ_apply, reversedBlockGibbsKernel_apply_eq_xyToZXYKernel M q]
      exact kernel_pow_comp_apply (xyToZXYKernel M) M.marginalXYKernel M.reversedBlockGibbsKernel
        (reversedBlockGibbsKernel_comp_xyToZXYKernel M) m q.2
    calc etvDist ((M.reversedBlockGibbsKernel ^ (m + 1)) q) M.jointZXY
        = etvDist (xyToZXYKernel M ∘ₘ ((M.marginalXYKernel ^ m) q.2))
            (xyToZXYKernel M ∘ₘ M.marginalXY) := by rw [hrepr, xyToZXYKernel_comp_marginalXY M]
      _ ≤ etvDist ((M.marginalXYKernel ^ m) q.2) M.marginalXY :=
            etvDist_comp_le (xyToZXYKernel M) (by simp [measure_univ])
      _ ≤ M₂ q.2 * ENNReal.ofReal (ρ ^ m) := hbound m q.2
  · have hpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm h0)
    obtain ⟨_, hρ1, M_dag, hMdag, hMdagInt, hbound⟩ := hρ
    let M' : X × Y → ℝ≥0∞ := fun xy ↦ ∫⁻ z, M_dag (z, xy.1, xy.2) ∂(M.condZGivenXY xy)
    have hM' : Measurable M' :=
      measurable_lintegral_comp M.condZGivenXY id measurable_id
        (f := fun (xy : X × Y) (z : Z) ↦ M_dag (z, xy.1, xy.2)) (by fun_prop)
    have hM'int : ∫⁻ xy, M' xy ∂M.marginalXY < ∞ := by
      calc ∫⁻ xy, M' xy ∂M.marginalXY
          = ∫⁻ p : (X × Y) × Z, M_dag (p.2, p.1.1, p.1.2) ∂(M.marginalXY ⊗ₘ M.condZGivenXY) := by
              rw [Measure.lintegral_compProd
                (f := fun p : (X × Y) × Z ↦ M_dag (p.2, p.1.1, p.1.2)) (by fun_prop)]
        _ = ∫⁻ p : X × Y × Z, M_dag (xyzToZXY p)
              ∂((M.marginalXY ⊗ₘ M.condZGivenXY).map
                (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))) := by
              rw [lintegral_map (f := fun p : X × Y × Z ↦ M_dag (xyzToZXY p))
                (by fun_prop) (by fun_prop)]
              rfl
        _ = ∫⁻ p : X × Y × Z, M_dag (xyzToZXY p) ∂M.joint := by
              rw [M.marginalXY_def, M.disintegrate_z_xy]
        _ = ∫⁻ q : Z × X × Y, M_dag q ∂M.jointZXY := by
              rw [M.jointZXY_def, lintegral_map (f := M_dag) hMdag measurable_xyzToZXY]
        _ < ∞ := hMdagInt
    refine ⟨mem_geometricRateSet_of_succ_bound_pos M.marginalXYKernel M.marginalXY hpos hρ1
      hM' hM'int ?_, h0⟩
    intro m xy
    let μ_xy : Measure (Z × X × Y) := (M.condZGivenXY xy).map (fun z ↦ (z, xy.1, xy.2))
    have : IsProbabilityMeasure μ_xy :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp [measure_univ]⟩
    have : IsProbabilityMeasure ((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy) := inferInstance
    let projK : Kernel (Z × X × Y) (X × Y) := Kernel.deterministic Prod.snd measurable_snd
    have hbase : projK ∘ₘ μ_xy = Measure.dirac xy := by
      dsimp only [projK]
      rw [Measure.deterministic_comp_eq_map, Measure.map_map measurable_snd (by fun_prop)]
      have hconst : (Prod.snd ∘ fun z : Z ↦ (z, xy.1, xy.2)) = fun _ : Z ↦ xy := rfl
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    have hpow : (M.marginalXYKernel ^ (m + 1)) ∘ₖ projK =
        projK ∘ₖ (M.reversedBlockGibbsKernel ^ (m + 1)) :=
      kernel_pow_comp projK M.reversedBlockGibbsKernel M.marginalXYKernel
        (projSnd_comp_reversedBlockGibbsKernel_aux M).symm (m + 1)
    have hrepr : (M.marginalXYKernel ^ (m + 1)) xy =
        ((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy).map Prod.snd := by
      have hstep : (M.marginalXYKernel ^ (m + 1)) ∘ₘ (projK ∘ₘ μ_xy) =
          projK ∘ₘ ((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy) := by
        rw [Measure.comp_assoc, hpow, ← Measure.comp_assoc]
      calc (M.marginalXYKernel ^ (m + 1)) xy
          = (M.marginalXYKernel ^ (m + 1)) ∘ₘ Measure.dirac xy := by
              rw [Measure.dirac_bind (Kernel.measurable _)]
        _ = (M.marginalXYKernel ^ (m + 1)) ∘ₘ (projK ∘ₘ μ_xy) := by rw [hbase]
        _ = projK ∘ₘ ((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy) := hstep
        _ = ((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy).map Prod.snd := by
              dsimp only [projK]
              exact Measure.deterministic_comp_eq_map measurable_snd
    calc etvDist ((M.marginalXYKernel ^ (m + 1)) xy) M.marginalXY
        = etvDist (((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy).map Prod.snd)
            (M.jointZXY.map Prod.snd) := by rw [hrepr, M.map_snd_jointZXY]
      _ ≤ etvDist ((M.reversedBlockGibbsKernel ^ (m + 1)) ∘ₘ μ_xy) M.jointZXY :=
            etvDist_map_le measurable_snd _ _
      _ ≤ ∫⁻ q, etvDist ((M.reversedBlockGibbsKernel ^ (m + 1)) q) M.jointZXY ∂μ_xy :=
            etvDist_comp_le_lintegral_etvDist (M.reversedBlockGibbsKernel ^ (m + 1)) μ_xy M.jointZXY
      _ = ∫⁻ z, etvDist ((M.reversedBlockGibbsKernel ^ (m + 1)) (z, xy.1, xy.2)) M.jointZXY
            ∂(M.condZGivenXY xy) := by
            rw [lintegral_map
              (f := fun q : Z × X × Y ↦
                etvDist ((M.reversedBlockGibbsKernel ^ (m + 1)) q) M.jointZXY)
              (measurable_etvDist_kernel (M.reversedBlockGibbsKernel ^ (m + 1)) M.jointZXY)
              (by fun_prop)]
      _ ≤ ∫⁻ z, M_dag (z, xy.1, xy.2) * ENNReal.ofReal (ρ ^ (m + 1)) ∂(M.condZGivenXY xy) :=
            lintegral_mono fun z ↦ hbound (m + 1) (z, xy.1, xy.2)
      _ ≤ ∫⁻ z, M_dag (z, xy.1, xy.2) * ENNReal.ofReal (ρ ^ m) ∂(M.condZGivenXY xy) := by
            refine lintegral_mono fun z ↦ ?_
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (pow_le_pow_of_le_one hpos.le hρ1 (Nat.le_succ m))) _
      _ = M' xy * ENNReal.ofReal (ρ ^ m) := lintegral_mul_const _ (by fun_prop)

/-- Main Theorem (Jin & Hobert, 2021, Proposition 2): the geometric convergence rates of the
block Gibbs sampler `K` and the out-of-order block Gibbs sampler `K^*` are equal. -/
theorem geometricConvergenceRate_blockGibbs_eq_outOfOrder
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    M.blockGibbsKernel.geometricConvergenceRate M.joint =
      M.outOfOrderKernel.geometricConvergenceRate M.twistedJointYZX :=
  le_antisymm
    (geometricConvergenceRate_le_of_pos_subset M.outOfOrderKernel M.twistedJointYZX
      M.blockGibbsKernel M.joint fun hpos hρ ↦
        M.geometricRateSet_marginalZ_subset_blockGibbs hpos
          (M.geometricRateSet_outOfOrder_subset_marginalZ hpos hρ))
    (geometricConvergenceRate_le_of_pos_subset M.blockGibbsKernel M.joint
      M.outOfOrderKernel M.twistedJointYZX fun hpos hρ ↦
        M.geometricRateSet_marginalXY_subset_outOfOrder hpos
          (M.geometricRateSet_blockGibbs_subset_marginalXY hpos hρ))

/-- Main Theorem (Jin & Hobert, 2021, Proposition 2): the block Gibbs sampler `K` is geometrically
ergodic with respect to `Π` if and only if the out-of-order block Gibbs sampler `K^*` is
geometrically ergodic with respect to `Π^*`. -/
theorem isGeometricallyErgodic_blockGibbs_iff_outOfOrder
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    M.blockGibbsKernel.IsGeometricallyErgodic M.joint ↔
      M.outOfOrderKernel.IsGeometricallyErgodic M.twistedJointYZX := by
  rw [M.blockGibbsKernel.isGeometricallyErgodic_iff_geometricConvergenceRate_lt_one M.joint,
    M.outOfOrderKernel.isGeometricallyErgodic_iff_geometricConvergenceRate_lt_one M.twistedJointYZX,
    M.geometricConvergenceRate_blockGibbs_eq_outOfOrder]

/-- Proposition 2 of Jin & Hobert (2021): either (i) `K` and `K^*` are both geometrically ergodic
with the same geometric convergence rate, or (ii) neither chain is geometrically ergodic. -/
theorem outOfOrder_convergence_dichotomy
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    (M.blockGibbsKernel.IsGeometricallyErgodic M.joint ∧
        M.outOfOrderKernel.IsGeometricallyErgodic M.twistedJointYZX ∧
        M.blockGibbsKernel.geometricConvergenceRate M.joint =
          M.outOfOrderKernel.geometricConvergenceRate M.twistedJointYZX) ∨
      (¬ M.blockGibbsKernel.IsGeometricallyErgodic M.joint ∧
        ¬ M.outOfOrderKernel.IsGeometricallyErgodic M.twistedJointYZX) := by
  by_cases h : M.blockGibbsKernel.IsGeometricallyErgodic M.joint
  · exact Or.inl ⟨h, M.isGeometricallyErgodic_blockGibbs_iff_outOfOrder.mp h,
      M.geometricConvergenceRate_blockGibbs_eq_outOfOrder⟩
  · exact Or.inr ⟨h, mt M.isGeometricallyErgodic_blockGibbs_iff_outOfOrder.mpr h⟩

/-- All five chains `K`, `K^*`, `K^†`, `K_{XY}`, and `K_Z` share the same geometric convergence
rate (Jin & Hobert, 2021, Section 2). -/
theorem geometricConvergenceRate_all_samplers_eq
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated Y]
    [MeasurableSpace.CountablyGenerated Z] :
    M.blockGibbsKernel.geometricConvergenceRate M.joint =
        M.outOfOrderKernel.geometricConvergenceRate M.twistedJointYZX ∧
      M.outOfOrderKernel.geometricConvergenceRate M.twistedJointYZX =
        M.reversedBlockGibbsKernel.geometricConvergenceRate M.jointZXY ∧
      M.reversedBlockGibbsKernel.geometricConvergenceRate M.jointZXY =
        M.marginalXYKernel.geometricConvergenceRate M.marginalXY ∧
      M.marginalXYKernel.geometricConvergenceRate M.marginalXY =
        M.marginalZKernel.geometricConvergenceRate M.marginalZ := by
  have h_dag_xy : M.reversedBlockGibbsKernel.geometricConvergenceRate M.jointZXY =
      M.marginalXYKernel.geometricConvergenceRate M.marginalXY :=
    le_antisymm
      (geometricConvergenceRate_le_of_pos_subset M.marginalXYKernel M.marginalXY
        M.reversedBlockGibbsKernel M.jointZXY fun hpos hρ ↦
          ((Set.ext_iff.mp M.geometricRateSet_marginalXY_eq_reversedBlockGibbs _).mp
            ⟨hρ, hpos.ne'⟩).1)
      (geometricConvergenceRate_le_of_pos_subset M.reversedBlockGibbsKernel M.jointZXY
        M.marginalXYKernel M.marginalXY fun hpos hρ ↦
          ((Set.ext_iff.mp M.geometricRateSet_marginalXY_eq_reversedBlockGibbs _).mpr
            ⟨hρ, hpos.ne'⟩).1)
  have h_xy_z : M.marginalXYKernel.geometricConvergenceRate M.marginalXY =
      M.marginalZKernel.geometricConvergenceRate M.marginalZ :=
    le_antisymm
      (geometricConvergenceRate_le_of_pos_subset M.marginalZKernel M.marginalZ
        M.marginalXYKernel M.marginalXY fun hpos hρ ↦
          ((Set.ext_iff.mp M.geometricRateSet_marginalXY_eq_marginalZ _).mpr
            ⟨hρ, hpos.ne'⟩).1)
      (geometricConvergenceRate_le_of_pos_subset M.marginalXYKernel M.marginalXY
        M.marginalZKernel M.marginalZ fun hpos hρ ↦
          ((Set.ext_iff.mp M.geometricRateSet_marginalXY_eq_marginalZ _).mp
            ⟨hρ, hpos.ne'⟩).1)
  have h_k_xy : M.blockGibbsKernel.geometricConvergenceRate M.joint =
      M.marginalXYKernel.geometricConvergenceRate M.marginalXY :=
    le_antisymm
      (geometricConvergenceRate_le_of_pos_subset M.marginalXYKernel M.marginalXY
        M.blockGibbsKernel M.joint fun hpos hρ ↦
          M.geometricRateSet_marginalZ_subset_blockGibbs hpos
            (((Set.ext_iff.mp M.geometricRateSet_marginalXY_eq_marginalZ _).mp
              ⟨hρ, hpos.ne'⟩).1))
      (geometricConvergenceRate_le_of_pos_subset M.blockGibbsKernel M.joint
        M.marginalXYKernel M.marginalXY fun hpos hρ ↦
          M.geometricRateSet_blockGibbs_subset_marginalXY hpos hρ)
  exact ⟨M.geometricConvergenceRate_blockGibbs_eq_outOfOrder,
    M.geometricConvergenceRate_blockGibbs_eq_outOfOrder.symm.trans (h_k_xy.trans h_dag_xy.symm),
    h_dag_xy, h_xy_z⟩

end ThreeBlockGibbsModel

section Instantiation

/-- Non-vacuity instantiation of Proposition 2 on `correlatedBoolModel`: the `Z`-marginal kernel
`K_Z` is constant (`Kernel.const Bool (Measure.dirac false)`), so all five chains (`K`, `K^*`,
`K^†`, `K_{XY}`, `K_Z`) are geometrically ergodic with geometric convergence rate `0`, even though
`Π^* ≠ Π`. -/
theorem correlatedBoolModel_isGeometricallyErgodic :
    correlatedBoolModel.blockGibbsKernel.IsGeometricallyErgodic correlatedBoolModel.joint ∧
      correlatedBoolModel.outOfOrderKernel.IsGeometricallyErgodic
        correlatedBoolModel.twistedJointYZX ∧
      correlatedBoolModel.blockGibbsKernel.geometricConvergenceRate
        correlatedBoolModel.joint = 0 ∧
      correlatedBoolModel.outOfOrderKernel.geometricConvergenceRate
        correlatedBoolModel.twistedJointYZX = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := correlatedBoolModel.geometricConvergenceRate_all_samplers_eq
  have hKZ_rate : correlatedBoolModel.marginalZKernel.geometricConvergenceRate
      correlatedBoolModel.marginalZ = 0 := by
    rw [correlatedBoolModel_marginalZKernel, correlatedBoolModel_marginalZ]
    exact Kernel.geometricConvergenceRate_const (Measure.dirac false)
  have hK_rate : correlatedBoolModel.blockGibbsKernel.geometricConvergenceRate
      correlatedBoolModel.joint = 0 :=
    h1.trans (h2.trans (h3.trans (h4.trans hKZ_rate)))
  have hKstar_rate : correlatedBoolModel.outOfOrderKernel.geometricConvergenceRate
      correlatedBoolModel.twistedJointYZX = 0 :=
    h1.symm.trans hK_rate
  refine ⟨?_, ?_, hK_rate, hKstar_rate⟩
  · rw [Kernel.isGeometricallyErgodic_iff_geometricConvergenceRate_lt_one, hK_rate]
    exact zero_lt_one
  · rw [Kernel.isGeometricallyErgodic_iff_geometricConvergenceRate_lt_one, hKstar_rate]
    exact zero_lt_one

end Instantiation

end RateTransfer

end

end Papers.arxiv_2110_14611
