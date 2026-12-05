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

public import PaperLib.MeasureTheory.Group.TranslationOverlap
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2110_14611.Samplers
public import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Total-Variation Bounds Relating the Block Gibbs and Out-of-Order Samplers

This module formalizes Proposition 1 of Jin and Hobert (2021, `arXiv:2110.14611`, Section 2),
establishing the total-variation inequalities `\eqref{eq:tvr1}` and `\eqref{eq:tvr2}` between the
valid block Gibbs sampler $K$, its $Z$-marginal chain $K_Z$, the out-of-order block Gibbs sampler
$K^*$, the $(X, Y)$-marginal chain $K_{XY}$, and the valid reordered block Gibbs sampler
$K^\dagger$, together with the averaged total-variation upper bounds used in Proposition 2.

## Main declarations

- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.initMeasureZ`: initial distribution $\nu_z$ on
  $\mathsf{Y} \times \mathsf{Z} \times \mathsf{X}$ with $Z = z$ a.s. and
  $X \sim \Pi_{X|Z}(\cdot \mid z)$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.initMeasureXZ`: initial distribution $\nu_{(x,z)}$
  on $\mathsf{X} \times \mathsf{Y}$ with $X = x$ a.s. and $Y \sim \Pi_{Y|XZ}(\cdot \mid x, z)$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.initMeasureXZ_ZXY`: initial distribution
  $\nu_{(x,z)}$ lifted to $\mathsf{Z} \times \mathsf{X} \times \mathsf{Y}$ for $K^\dagger$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.etvDist_blockGibbsKernel_pow_le_marginalZKernel`,
  `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.etvDist_marginalZKernel_pow_le_outOfOrderKernel`:
  Proposition 1, inequality `\eqref{eq:tvr1}`.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.etvDist_outOfOrderKernel_pow_le_marginalXYKernel`,
  `ThreeBlockGibbsModel.etvDist_marginalXYKernel_pow_le_reversedBlockGibbsKernel`:
  Proposition 1, inequality `\eqref{eq:tvr2}`.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.etvDist_marginalZKernel_pow_le_lintegral` and
  `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.etvDist_outOfOrderKernel_pow_le_lintegral`:
  averaged total-variation upper bounds from the proof of Proposition 2.

## Source correspondence

- Zhumengmeng Jin and James P. Hobert, "On the convergence rate of the ``out-of-order'' block
  Gibbs sampler", `arXiv:2110.14611` (2021), Section 2, Proposition 1 (`\eqref{eq:tvr1}`,
  `\eqref{eq:tvr2}`, `\eqref{eq:1}`, `\eqref{eq:2}`) and Proposition 2 (averaged TV bounds).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2110_14611

public section

namespace ThreeBlockGibbsModel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (M : ThreeBlockGibbsModel X Y Z)

private lemma isProbabilityMeasure_map_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp [measure_univ]⟩

private lemma measurable_lintegral_kernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    (g : α → β) (hg : Measurable g) {f : α → γ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ ∫⁻ c, f a c ∂(κ (g a)) := by
  have h1 : (fun a ↦ ∫⁻ c, f a c ∂(κ (g a))) =
      fun a ↦ ∫⁻ c, f a c ∂((κ.comap g hg) a) := by
    ext a; simp
  rw [h1]
  exact hf.lintegral_kernel_prod_right

section InitialMeasures

/-- Initial distribution `ν_z` on `Y × Z × X` concentrated at `Y = y₀`, `Z = z` with
`X ~ Π_{X|Z}(· | z)` (Proposition 1 of Jin & Hobert, 2021). Because `K^*((y, z, x), ·)` is
independent of `y` (Remark 1), the evolution under `K^*` is independent of `y₀`. -/
noncomputable def initMeasureZ (y₀ : Y) (z : Z) : Measure (Y × Z × X) :=
  (M.condXGivenZ z).map (fun x ↦ (y₀, z, x))

/-- Initial distribution `ν_{(x, z)}` on `X × Y` concentrated at `X = x` with
`Y ~ Π_{Y|XZ}(· | x, z)` (Proposition 1 of Jin & Hobert, 2021). -/
noncomputable def initMeasureXZ (x : X) (z : Z) : Measure (X × Y) :=
  (M.condYGivenXZ (x, z)).map (fun y ↦ (x, y))

/-- Initial distribution `ν_{(x, z)}` lifted to `Z × X × Y` with `Z = z₀`, `X = x`, and
`Y ~ Π_{Y|XZ}(· | x, z)`, used for the valid reordered chain `K^†`. -/
noncomputable def initMeasureXZ_ZXY (z₀ : Z) (x : X) (z : Z) : Measure (Z × X × Y) :=
  (M.condYGivenXZ (x, z)).map (fun y ↦ (z₀, x, y))

instance (y₀ : Y) (z : Z) : IsProbabilityMeasure (M.initMeasureZ y₀ z) :=
  isProbabilityMeasure_map_measurable _ (by fun_prop)

instance (x : X) (z : Z) : IsProbabilityMeasure (M.initMeasureXZ x z) :=
  isProbabilityMeasure_map_measurable _ (by fun_prop)

instance (z₀ : Z) (x : X) (z : Z) : IsProbabilityMeasure (M.initMeasureXZ_ZXY z₀ x z) :=
  isProbabilityMeasure_map_measurable _ (by fun_prop)

/-- Projecting `initMeasureXZ_ZXY z₀ x z` onto `X × Y` recovers `initMeasureXZ x z`. -/
theorem map_snd_initMeasureXZ_ZXY (z₀ : Z) (x : X) (z : Z) :
    (M.initMeasureXZ_ZXY z₀ x z).map Prod.snd = M.initMeasureXZ x z := by
  unfold initMeasureXZ_ZXY initMeasureXZ
  rw [Measure.map_map measurable_snd (by fun_prop)]
  rfl

/-- Projecting `jointZXY` onto `X × Y` recovers `marginalXY`. -/
theorem map_snd_jointZXY : M.jointZXY.map Prod.snd = M.marginalXY := by
  rw [M.jointZXY_def, M.marginalXY_def, Measure.map_map measurable_snd measurable_xyzToZXY]
  rfl

end InitialMeasures

section CouplingKernels

/-- One-step lifting kernel `Z ⇢ X × Y × Z` mapping `z` to
`Π_{Z|XY}(dz' | x', y') Π_{XY|Z}(dx', dy' | z)`. -/
private noncomputable def zToBlockKernel : Kernel Z (X × Y × Z) :=
  (M.condXYGivenZ ⊗ₖ (M.condZGivenXY.comap Prod.snd measurable_snd)).map
    (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))

private instance : IsMarkovKernel (zToBlockKernel M) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma lintegral_zToBlockKernel (z : Z) {f : X × Y × Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p', f p' ∂(zToBlockKernel M z) =
      ∫⁻ xy, ∫⁻ z', f (xy.1, xy.2, z') ∂(M.condZGivenXY xy) ∂(M.condXYGivenZ z) := by
  rw [zToBlockKernel, Kernel.map_apply _ (by fun_prop), lintegral_map (f := f) hf (by fun_prop),
    Kernel.lintegral_compProd (f := fun a : (X × Y) × Z ↦ f (a.1.1, a.1.2, a.2))
      _ _ _ (by fun_prop)]
  rfl

private lemma blockGibbsKernel_apply_eq_zToBlockKernel (p : X × Y × Z) :
    M.blockGibbsKernel p = zToBlockKernel M p.2.2 := by
  refine Measure.ext fun s hs ↦ ?_
  have hind : Measurable (s.indicator (1 : X × Y × Z → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    M.lintegral_blockGibbsKernel p hind, lintegral_zToBlockKernel M p.2.2 hind]

private lemma blockGibbsKernel_comp_zToBlockKernel :
    M.blockGibbsKernel ∘ₖ zToBlockKernel M = zToBlockKernel M ∘ₖ M.marginalZKernel := by
  ext z s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    lintegral_zToBlockKernel M z (Kernel.measurable_coe _ hs),
    M.marginalZKernel_def, Kernel.lintegral_comp _ _ _ (Kernel.measurable_coe _ hs)]
  congr 1 with xy
  congr 1 with z₁
  rw [blockGibbsKernel_apply_eq_zToBlockKernel M (xy.1, xy.2, z₁)]

private lemma zToBlockKernel_comp_marginalZ :
    zToBlockKernel M ∘ₘ M.marginalZ = M.joint := by
  refine Measure.ext fun s hs ↦ ?_
  let ind : X × Y × Z → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  have hev : ∀ z : Z, zToBlockKernel M z s = ∫⁻ p', ind p' ∂(zToBlockKernel M z) :=
    fun z ↦ (lintegral_indicator_one hs).symm
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  simp_rw [hev, lintegral_zToBlockKernel M _ hind]
  have hind2 : Measurable (fun xy : X × Y ↦ ∫⁻ z', ind (xy.1, xy.2, z') ∂(M.condZGivenXY xy)) := by
    fun_prop
  have hz : (M.marginalXY ⊗ₘ M.condZGivenXY).map (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2)) =
      M.joint := M.disintegrate_z_xy
  rw [← Measure.lintegral_compProd
      (f := fun p : Z × (X × Y) ↦ ∫⁻ z', ind (p.2.1, p.2.2, z') ∂(M.condZGivenXY p.2))
      (hind2.comp (by fun_prop)),
    ← lintegral_map (f := fun xy : X × Y ↦ ∫⁻ z', ind (xy.1, xy.2, z') ∂(M.condZGivenXY xy))
      hind2 measurable_snd,
    ← Measure.snd, Measure.snd_compProd M.marginalZ M.condXYGivenZ,
    M.condXYGivenZ_comp_marginalZ,
    ← Measure.lintegral_compProd (f := fun p : (X × Y) × Z ↦ ind (p.1.1, p.1.2, p.2)) (by fun_prop)]
  calc ∫⁻ p : (X × Y) × Z, ind (p.1.1, p.1.2, p.2) ∂(M.marginalXY ⊗ₘ M.condZGivenXY)
      = ∫⁻ p : X × Y × Z, ind p
          ∂((M.marginalXY ⊗ₘ M.condZGivenXY).map
            (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))) := by
          rw [lintegral_map (f := ind) hind (by fun_prop)]
    _ = ∫⁻ p : X × Y × Z, ind p ∂M.joint := by rw [hz]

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

private lemma kernel_pow_comp_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : Kernel β α) (η : Kernel β β) (κ : Kernel α α)
    [IsMarkovKernel e] [IsMarkovKernel η] [IsMarkovKernel κ]
    (h : κ ∘ₖ e = e ∘ₖ η) (m : ℕ) (μ : Measure β) :
    (κ ^ m) ∘ₘ (e ∘ₘ μ) = e ∘ₘ ((η ^ m) ∘ₘ μ) := by
  rw [Measure.comp_assoc, kernel_pow_comp e η κ h m, ← Measure.comp_assoc]

/-- Exact representation of `(K^{m+1})((x, y, z), ·)` as `zToBlockKernel ∘ₘ ((K_Z^m) z)`. -/
private lemma blockGibbsKernel_pow_succ_eq (m : ℕ) (p : X × Y × Z) :
    (M.blockGibbsKernel ^ (m + 1)) p = zToBlockKernel M ∘ₘ ((M.marginalZKernel ^ m) p.2.2) := by
  rw [kernel_pow_succ_apply, blockGibbsKernel_apply_eq_zToBlockKernel M p]
  exact kernel_pow_comp_apply (zToBlockKernel M) M.marginalZKernel M.blockGibbsKernel
    (blockGibbsKernel_comp_zToBlockKernel M) m p.2.2

/-- Two-step coupling kernel `Y × Z × X ⇢ Z` mapping `(y'', z'', x')` to
`Π_{Z|XY}(dz' | x', y') Π_{Y|XZ}(dy' | x', z'')` (used in `\eqref{eq:1}`). -/
private noncomputable def yzxToZKernel : Kernel (Y × Z × X) Z :=
  ((M.condYGivenXZ.comap (fun q : Y × Z × X ↦ (q.2.2, q.2.1)) (by fun_prop)) ⊗ₖ
    (M.condZGivenXY.comap (fun p : (Y × Z × X) × Y ↦ (p.1.2.2, p.2)) (by fun_prop))).map
      Prod.snd

private instance : IsMarkovKernel (yzxToZKernel M) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

private lemma lintegral_yzxToZKernel (q : Y × Z × X) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z', f z' ∂(yzxToZKernel M q) =
      ∫⁻ y', ∫⁻ z', f z' ∂(M.condZGivenXY (q.2.2, y')) ∂(M.condYGivenXZ (q.2.2, q.2.1)) := by
  rw [yzxToZKernel, Kernel.map_apply _ measurable_snd, lintegral_map (f := f) hf measurable_snd,
    Kernel.lintegral_compProd (f := fun a : Y × Z ↦ f a.2) _ _ _ (hf.comp measurable_snd)]
  rfl

private lemma yzxToZKernel_comp_initMeasureZ (y₀ : Y) (z : Z) :
    yzxToZKernel M ∘ₘ M.initMeasureZ y₀ z = M.marginalZKernel z := by
  refine Measure.ext fun s hs ↦ ?_
  have hind : Measurable (s.indicator (1 : Z → ℝ≥0∞)) := measurable_const.indicator hs
  unfold initMeasureZ
  rw [M.marginalZKernel_def, Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (f := fun q ↦ yzxToZKernel M q s)
      (Kernel.measurable_coe _ hs) (by fun_prop),
    Kernel.comp_apply' _ _ _ hs, M.lintegral_condXYGivenZ z
      (f := fun xy : X × Y ↦ M.condZGivenXY xy s) (Kernel.measurable_coe _ hs)]
  congr 1 with x''
  rw [← lintegral_indicator_one hs, lintegral_yzxToZKernel M (y₀, z, x'') hind]
  congr 1 with y'
  exact lintegral_indicator_one hs

private lemma marginalZKernel_comp_yzxToZKernel :
    M.marginalZKernel ∘ₖ yzxToZKernel M = yzxToZKernel M ∘ₖ M.outOfOrderKernel := by
  ext q s hs
  have hind : Measurable (s.indicator (1 : Z → ℝ≥0∞)) := measurable_const.indicator hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    lintegral_yzxToZKernel M q (Kernel.measurable_coe _ hs),
    M.lintegral_outOfOrderKernel q (Kernel.measurable_coe _ hs)]
  congr 1 with y'
  congr 1 with z₁
  rw [M.marginalZKernel_def, Kernel.comp_apply' _ _ _ hs,
    M.lintegral_condXYGivenZ z₁ (f := fun xy : X × Y ↦ M.condZGivenXY xy s)
      (Kernel.measurable_coe _ hs)]
  congr 1 with x'
  rw [← lintegral_indicator_one hs, lintegral_yzxToZKernel M (y', z₁, x') hind]
  congr 1 with y₂
  exact (lintegral_indicator_one hs).symm

private lemma yzxToZKernel_comp_twistedJointYZX :
    yzxToZKernel M ∘ₘ M.twistedJointYZX = M.marginalZ := by
  refine Measure.ext fun s hs ↦ ?_
  let ind : Z → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  have hev : ∀ q : Y × Z × X, yzxToZKernel M q s = ∫⁻ z', ind z' ∂(yzxToZKernel M q) :=
    fun q ↦ (lintegral_indicator_one hs).symm
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  simp_rw [hev, lintegral_yzxToZKernel M _ hind]
  have h_inner : Measurable (fun q : Y × Z × X ↦
      ∫⁻ y', ∫⁻ z', ind z' ∂(M.condZGivenXY (q.2.2, y')) ∂(M.condYGivenXZ (q.2.2, q.2.1))) :=
    measurable_lintegral_kernel M.condYGivenXZ
      (fun q : Y × Z × X ↦ (q.2.2, q.2.1)) (by fun_prop)
      (f := fun (q : Y × Z × X) (y' : Y) ↦ ∫⁻ z', ind z' ∂(M.condZGivenXY (q.2.2, y')))
      (by fun_prop)
  have h1 : M.twistedJointYZX =
      (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
        (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2)) := by
    rw [M.twistedJointYZX_def, M.twistedJoint_def, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let h : X × Z → ℝ≥0∞ := fun xz ↦
    ∫⁻ y', ∫⁻ z', ind z' ∂(M.condZGivenXY (xz.1, y')) ∂(M.condYGivenXZ xz)
  have hh : Measurable h := by dsimp only [h]; fun_prop
  have hh_z : Measurable (fun z : Z ↦ ∫⁻ x, h (x, z) ∂(M.condXGivenZ z)) :=
    (by unfold Function.uncurry; fun_prop :
      Measurable (Function.uncurry fun (z : Z) (x : X) ↦ h (x, z))).lintegral_kernel_prod_right
  have hsnd : M.marginalYZ.map Prod.snd = M.marginalZ := by
    rw [M.marginalYZ_def, Measure.map_map measurable_snd measurable_projYZ]; rfl
  have hxz : (M.marginalZ ⊗ₘ M.condXGivenZ).map Prod.swap = M.marginalXZ := M.disintegrate_xz
  have hy : (M.marginalXZ ⊗ₘ M.condYGivenXZ).map
      (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) = M.joint := M.disintegrate_y_xz
  rw [h1, lintegral_map (f := fun q : Y × Z × X ↦
      ∫⁻ y', ∫⁻ z', ind z' ∂(M.condZGivenXY (q.2.2, y')) ∂(M.condYGivenXZ (q.2.2, q.2.1)))
      h_inner (by fun_prop),
    Measure.lintegral_compProd (f := fun p : (Y × Z) × X ↦ h (p.2, p.1.2)) (by fun_prop)]
  simp only [Kernel.comap_apply]
  rw [← lintegral_map (f := fun z : Z ↦ ∫⁻ x, h (x, z) ∂(M.condXGivenZ z)) hh_z measurable_snd,
    hsnd, ← Measure.lintegral_compProd (f := fun zx : Z × X ↦ h (zx.2, zx.1)) (by fun_prop)]
  have hswap_xz : ∫⁻ zx : Z × X, h (zx.2, zx.1) ∂(M.marginalZ ⊗ₘ M.condXGivenZ) =
      ∫⁻ xz : X × Z, h xz ∂M.marginalXZ := by
    rw [← hxz, lintegral_map (f := h) hh measurable_swap]
    rfl
  rw [hswap_xz]
  change ∫⁻ xz : X × Z, ∫⁻ y', ∫⁻ z', ind z' ∂(M.condZGivenXY (xz.1, y')) ∂(M.condYGivenXZ xz)
      ∂M.marginalXZ = ∫⁻ z : Z, ind z ∂M.marginalZ
  rw [← Measure.lintegral_compProd
      (f := fun p : (X × Z) × Y ↦ ∫⁻ z', ind z' ∂(M.condZGivenXY (p.1.1, p.2))) (by fun_prop)]
  have h_xy : ∫⁻ p : (X × Z) × Y, ∫⁻ z', ind z' ∂(M.condZGivenXY (p.1.1, p.2))
      ∂(M.marginalXZ ⊗ₘ M.condYGivenXZ) =
      ∫⁻ xy : X × Y, ∫⁻ z', ind z' ∂(M.condZGivenXY xy) ∂M.marginalXY := by
    calc ∫⁻ p : (X × Z) × Y, ∫⁻ z', ind z' ∂(M.condZGivenXY (p.1.1, p.2))
          ∂(M.marginalXZ ⊗ₘ M.condYGivenXZ)
        = ∫⁻ p : X × Y × Z, ∫⁻ z', ind z' ∂(M.condZGivenXY (projXY p))
            ∂((M.marginalXZ ⊗ₘ M.condYGivenXZ).map
              (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2))) := by
            rw [lintegral_map
              (f := fun p : X × Y × Z ↦ ∫⁻ z', ind z' ∂(M.condZGivenXY (projXY p)))
              (by fun_prop) (by fun_prop)]
            rfl
      _ = ∫⁻ p : X × Y × Z, ∫⁻ z', ind z' ∂(M.condZGivenXY (projXY p)) ∂M.joint := by rw [hy]
      _ = ∫⁻ xy : X × Y, ∫⁻ z', ind z' ∂(M.condZGivenXY xy) ∂M.marginalXY := by
            rw [M.marginalXY_def, lintegral_map
              (f := fun xy : X × Y ↦ ∫⁻ z', ind z' ∂(M.condZGivenXY xy))
              (by fun_prop) measurable_projXY]
  rw [h_xy, ← Measure.lintegral_compProd (f := fun p : (X × Y) × Z ↦ ind p.2) (by fun_prop),
    ← lintegral_map (f := ind) hind measurable_snd, ← Measure.snd,
    Measure.snd_compProd M.marginalXY M.condZGivenXY, M.condZGivenXY_comp_marginalXY]

/-- Equation `\eqref{eq:1}` of Jin & Hobert (2021): for every `m : ℕ` and `y₀ : Y`,
`(K_Z^{m+1})(z, ·) = yzxToZKernel ∘ₘ ((K^{*m}) ∘ₘ ν_z)`. -/
private lemma marginalZKernel_pow_succ_eq (m : ℕ) (y₀ : Y) (z : Z) :
    (M.marginalZKernel ^ (m + 1)) z =
      yzxToZKernel M ∘ₘ ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) := by
  rw [kernel_pow_succ_apply, ← yzxToZKernel_comp_initMeasureZ M y₀ z]
  exact kernel_pow_comp_measure (yzxToZKernel M) M.outOfOrderKernel M.marginalZKernel
    (marginalZKernel_comp_yzxToZKernel M) m (M.initMeasureZ y₀ z)

/-- Two-step coupling kernel `X × Y ⇢ Y × Z × X` mapping `(x'', y')` to
`Π_{X|Z}(dx' | z') Π_{Z|XY}(dz' | x'', y')` (used in `\eqref{eq:2}`). -/
private noncomputable def xyToYZXKernel : Kernel (X × Y) (Y × Z × X) :=
  (((Kernel.deterministic Prod.snd measurable_snd) ⊗ₖ
    (M.condZGivenXY.comap Prod.fst measurable_fst)) ⊗ₖ
    (M.condXGivenZ.comap (fun p : (X × Y) × (Y × Z) ↦ p.2.2) (by fun_prop))).map
      (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2))

private instance : IsMarkovKernel (xyToYZXKernel M) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma lintegral_xyToYZXKernel (xy : X × Y) {f : Y × Z × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(xyToYZXKernel M xy) =
      ∫⁻ z', ∫⁻ x', f (xy.2, z', x') ∂(M.condXGivenZ z') ∂(M.condZGivenXY xy) := by
  have hf2 : Measurable (fun yz : Y × Z ↦ ∫⁻ x', f (yz.1, yz.2, x') ∂(M.condXGivenZ yz.2)) :=
    measurable_lintegral_kernel M.condXGivenZ Prod.snd measurable_snd
      (f := fun (yz : Y × Z) (x' : X) ↦ f (yz.1, yz.2, x')) (by fun_prop)
  rw [xyToYZXKernel, Kernel.map_apply _ (by fun_prop), lintegral_map (f := f) hf (by fun_prop),
    Kernel.lintegral_compProd
      (f := fun a : (Y × Z) × X ↦ f (a.1.1, a.1.2, a.2)) _ _ _ (by fun_prop)]
  simp only [Kernel.comap_apply]
  rw [Kernel.lintegral_compProd
      (f := fun yz : Y × Z ↦ ∫⁻ x', f (yz.1, yz.2, x') ∂(M.condXGivenZ yz.2))
      (Kernel.deterministic Prod.snd measurable_snd)
      (M.condZGivenXY.comap Prod.fst measurable_fst) xy hf2,
    Kernel.deterministic_apply]
  simp only [Kernel.comap_apply]
  rw [lintegral_dirac' _ (by fun_prop)]

private lemma xyToYZXKernel_comp_initMeasureXZ (y : Y) (z : Z) (x : X) :
    xyToYZXKernel M ∘ₘ M.initMeasureXZ x z = M.outOfOrderKernel (y, z, x) := by
  refine Measure.ext fun s hs ↦ ?_
  have hind : Measurable (s.indicator (1 : Y × Z × X → ℝ≥0∞)) := measurable_const.indicator hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  unfold initMeasureXZ
  rw [lintegral_map (f := fun xy ↦ xyToYZXKernel M xy s)
      (Kernel.measurable_coe _ hs) (by fun_prop),
    M.lintegral_outOfOrderKernel (y, z, x) hind]
  congr 1 with y'
  rw [← lintegral_indicator_one hs, lintegral_xyToYZXKernel M (x, y') hind]

private lemma outOfOrderKernel_comp_xyToYZXKernel :
    M.outOfOrderKernel ∘ₖ xyToYZXKernel M = xyToYZXKernel M ∘ₖ M.marginalXYKernel := by
  ext xy s hs
  have hind : Measurable (s.indicator (1 : Y × Z × X → ℝ≥0∞)) := measurable_const.indicator hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    lintegral_xyToYZXKernel M xy (Kernel.measurable_coe _ hs),
    M.marginalXYKernel_def, Kernel.lintegral_comp _ _ _ (Kernel.measurable_coe _ hs)]
  congr 1 with z₁
  rw [M.lintegral_condXYGivenZ z₁
    (f := fun xy' : X × Y ↦ xyToYZXKernel M xy' s) (Kernel.measurable_coe _ hs)]
  congr 1 with x₁
  rw [← lintegral_indicator_one hs, M.lintegral_outOfOrderKernel (xy.2, z₁, x₁) hind]
  congr 1 with y'
  rw [← lintegral_indicator_one hs, lintegral_xyToYZXKernel M (x₁, y') hind]

private lemma xyToYZXKernel_comp_marginalXY :
    xyToYZXKernel M ∘ₘ M.marginalXY = M.twistedJointYZX := by
  refine Measure.ext fun s hs ↦ ?_
  have hind : Measurable (s.indicator (1 : Y × Z × X → ℝ≥0∞)) := measurable_const.indicator hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs,
    M.lintegral_twistedJointYZX hind]
  congr 1 with xy
  rw [← lintegral_indicator_one hs, lintegral_xyToYZXKernel M xy hind]

/-- Equation `\eqref{eq:2}` of Jin & Hobert (2021): for every `m : ℕ`,
`(K^{*(m+1)})((y, z, x), ·) = xyToYZXKernel ∘ₘ ((K_{XY}^m) ∘ₘ ν_{(x,z)})`. -/
private lemma outOfOrderKernel_pow_succ_eq (m : ℕ) (y : Y) (z : Z) (x : X) :
    (M.outOfOrderKernel ^ (m + 1)) (y, z, x) =
      xyToYZXKernel M ∘ₘ ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) := by
  rw [kernel_pow_succ_apply, ← xyToYZXKernel_comp_initMeasureXZ M y z x]
  exact kernel_pow_comp_measure (xyToYZXKernel M) M.marginalXYKernel M.outOfOrderKernel
    (outOfOrderKernel_comp_xyToYZXKernel M) m (M.initMeasureXZ x z)

private lemma projSnd_comp_reversedBlockGibbsKernel :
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

/-- Marginalizing `((K^{† m}) ∘ₘ initMeasureXZ_ZXY z₀ x z)` onto `(X, Y)` yields
`(K_{XY}^m) ∘ₘ initMeasureXZ x z` (unnumbered display at the end of Proposition 1). -/
theorem map_snd_reversedBlockGibbsKernel_pow_comp_initMeasureXZ_ZXY (m : ℕ) (z₀ : Z) (x : X)
    (z : Z) :
    (((M.reversedBlockGibbsKernel ^ m) ∘ₘ M.initMeasureXZ_ZXY z₀ x z).map Prod.snd) =
      (M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z := by
  let projK : Kernel (Z × X × Y) (X × Y) := Kernel.deterministic Prod.snd measurable_snd
  calc (((M.reversedBlockGibbsKernel ^ m) ∘ₘ M.initMeasureXZ_ZXY z₀ x z).map Prod.snd)
      = projK ∘ₘ ((M.reversedBlockGibbsKernel ^ m) ∘ₘ M.initMeasureXZ_ZXY z₀ x z) := by
          rw [Measure.deterministic_comp_eq_map]
    _ = (M.marginalXYKernel ^ m) ∘ₘ (projK ∘ₘ M.initMeasureXZ_ZXY z₀ x z) :=
          (kernel_pow_comp_measure projK M.reversedBlockGibbsKernel M.marginalXYKernel
            (projSnd_comp_reversedBlockGibbsKernel M).symm m (M.initMeasureXZ_ZXY z₀ x z)).symm
    _ = (M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z := by
          rw [Measure.deterministic_comp_eq_map, M.map_snd_initMeasureXZ_ZXY z₀ x z]

end CouplingKernels

section Proposition1

/-- Proposition 1 of Jin & Hobert (2021), first inequality of `\eqref{eq:tvr1}` (`etvDist` form):
for every `m : ℕ` (`n = m + 1`) and `(x, y, z) ∈ X × Y × Z`,
`etvDist ((K^{m+1})(x, y, z)) Π ≤ etvDist ((K_Z^m) z) Π_Z`. -/
theorem etvDist_blockGibbsKernel_pow_le_marginalZKernel (m : ℕ) (x : X) (y : Y) (z : Z) :
    etvDist ((M.blockGibbsKernel ^ (m + 1)) (x, y, z)) M.joint ≤
      etvDist ((M.marginalZKernel ^ m) z) M.marginalZ := by
  have : IsProbabilityMeasure ((M.marginalZKernel ^ m) z) := inferInstance
  rw [blockGibbsKernel_pow_succ_eq M m (x, y, z), ← zToBlockKernel_comp_marginalZ M]
  exact etvDist_comp_le (zToBlockKernel M) (by simp [measure_univ])

/-- Proposition 1 of Jin & Hobert (2021), second inequality of `\eqref{eq:tvr1}` (`etvDist` form):
for every `m : ℕ` (`n = m + 2`), `y₀ : Y`, and `z : Z`,
`etvDist ((K_Z^{m+1}) z) Π_Z ≤ etvDist ((K^{*m}) ∘ₘ ν_z) Π^*_{YZX}`. -/
theorem etvDist_marginalZKernel_pow_le_outOfOrderKernel (m : ℕ) (y₀ : Y) (z : Z) :
    etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ ≤
      etvDist ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) M.twistedJointYZX := by
  have : IsProbabilityMeasure ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) := inferInstance
  rw [marginalZKernel_pow_succ_eq M m y₀ z, ← yzxToZKernel_comp_twistedJointYZX M]
  exact etvDist_comp_le (yzxToZKernel M) (by simp [measure_univ])

/-- Proposition 1 of Jin & Hobert (2021), full chain `\eqref{eq:tvr1}` (`etvDist` form) for
`n = m + 2`: `etvDist ((K^{m+2})(x, y, z)) Π ≤ etvDist ((K_Z^{m+1}) z) Π_Z ≤
etvDist ((K^{*m}) ∘ₘ ν_z) Π^*_{YZX}`. -/
theorem etvDist_blockGibbsKernel_pow_le_outOfOrderKernel (m : ℕ) (x : X) (y : Y) (z : Z) :
    etvDist ((M.blockGibbsKernel ^ (m + 2)) (x, y, z)) M.joint ≤
      etvDist ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y z) M.twistedJointYZX :=
  (M.etvDist_blockGibbsKernel_pow_le_marginalZKernel (m + 1) x y z).trans
    (M.etvDist_marginalZKernel_pow_le_outOfOrderKernel m y z)

/-- Proposition 1 of Jin & Hobert (2021), first inequality of `\eqref{eq:tvr1}` (`tvDist` form). -/
theorem tvDist_blockGibbsKernel_pow_le_marginalZKernel (m : ℕ) (x : X) (y : Y) (z : Z) :
    tvDist ((M.blockGibbsKernel ^ (m + 1)) (x, y, z)) M.joint ≤
      tvDist ((M.marginalZKernel ^ m) z) M.marginalZ := by
  have : IsProbabilityMeasure ((M.blockGibbsKernel ^ (m + 1)) (x, y, z)) := inferInstance
  have : IsProbabilityMeasure ((M.marginalZKernel ^ m) z) := inferInstance
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist]
  exact M.etvDist_blockGibbsKernel_pow_le_marginalZKernel m x y z

/-- Proposition 1 of Jin & Hobert (2021), second inequality of `\eqref{eq:tvr1}` (`tvDist` form). -/
theorem tvDist_marginalZKernel_pow_le_outOfOrderKernel (m : ℕ) (y₀ : Y) (z : Z) :
    tvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ ≤
      tvDist ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) M.twistedJointYZX := by
  have : IsProbabilityMeasure ((M.marginalZKernel ^ (m + 1)) z) := inferInstance
  have : IsProbabilityMeasure ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) := inferInstance
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist]
  exact M.etvDist_marginalZKernel_pow_le_outOfOrderKernel m y₀ z

/-- Proposition 1 of Jin & Hobert (2021), first inequality of `\eqref{eq:tvr2}` (`etvDist` form):
for every `m : ℕ` (`n = m + 1`) and `(y, z, x) ∈ Y × Z × X`,
`etvDist ((K^{*(m+1)})(y, z, x)) Π^*_{YZX} ≤ etvDist ((K_{XY}^m) ∘ₘ ν_{(x,z)}) Π_{XY}`. -/
theorem etvDist_outOfOrderKernel_pow_le_marginalXYKernel (m : ℕ) (y : Y) (z : Z) (x : X) :
    etvDist ((M.outOfOrderKernel ^ (m + 1)) (y, z, x)) M.twistedJointYZX ≤
      etvDist ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) M.marginalXY := by
  have : IsProbabilityMeasure ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) := inferInstance
  rw [outOfOrderKernel_pow_succ_eq M m y z x, ← xyToYZXKernel_comp_marginalXY M]
  exact etvDist_comp_le (xyToYZXKernel M) (by simp [measure_univ])

/-- Proposition 1 of Jin & Hobert (2021), second inequality of `\eqref{eq:tvr2}` (`etvDist` form):
for every `m : ℕ` (`n = m + 1`), `z₀ : Z`, and `(x, z) ∈ X × Z`,
`etvDist ((K_{XY}^m) ∘ₘ ν_{(x,z)}) Π_{XY} ≤ etvDist ((K^{\dagger m}) ∘ₘ ν_{(x,z)}) Π_{ZXY}`. -/
theorem etvDist_marginalXYKernel_pow_le_reversedBlockGibbsKernel (m : ℕ) (z₀ : Z) (x : X) (z : Z) :
    etvDist ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) M.marginalXY ≤
      etvDist ((M.reversedBlockGibbsKernel ^ m) ∘ₘ M.initMeasureXZ_ZXY z₀ x z) M.jointZXY := by
  rw [← M.map_snd_reversedBlockGibbsKernel_pow_comp_initMeasureXZ_ZXY m z₀ x z,
    ← M.map_snd_jointZXY]
  exact etvDist_map_le measurable_snd _ _

/-- Proposition 1 of Jin & Hobert (2021), first inequality of `\eqref{eq:tvr2}` (`tvDist` form). -/
theorem tvDist_outOfOrderKernel_pow_le_marginalXYKernel (m : ℕ) (y : Y) (z : Z) (x : X) :
    tvDist ((M.outOfOrderKernel ^ (m + 1)) (y, z, x)) M.twistedJointYZX ≤
      tvDist ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) M.marginalXY := by
  have : IsProbabilityMeasure ((M.outOfOrderKernel ^ (m + 1)) (y, z, x)) := inferInstance
  have : IsProbabilityMeasure ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) := inferInstance
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist]
  exact M.etvDist_outOfOrderKernel_pow_le_marginalXYKernel m y z x

/-- Proposition 1 of Jin & Hobert (2021), second inequality of `\eqref{eq:tvr2}` (`tvDist` form). -/
theorem tvDist_marginalXYKernel_pow_le_reversedBlockGibbsKernel (m : ℕ) (z₀ : Z) (x : X) (z : Z) :
    tvDist ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) M.marginalXY ≤
      tvDist ((M.reversedBlockGibbsKernel ^ m) ∘ₘ M.initMeasureXZ_ZXY z₀ x z) M.jointZXY := by
  have : IsProbabilityMeasure ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) := inferInstance
  have : IsProbabilityMeasure ((M.reversedBlockGibbsKernel ^ m) ∘ₘ M.initMeasureXZ_ZXY z₀ x z) :=
    inferInstance
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist]
  exact M.etvDist_marginalXYKernel_pow_le_reversedBlockGibbsKernel m z₀ x z

end Proposition1

section AveragedBounds

variable [MeasurableSpace.CountablyGenerated X]
  [MeasurableSpace.CountablyGenerated Y]
  [MeasurableSpace.CountablyGenerated Z]

/-- Averaged total-variation bound from the proof of Proposition 2 (line 655 of Jin & Hobert,
2021): for every `m : ℕ`, `y₀ : Y`, and `z : Z`,
`etvDist ((K_Z^{m+1}) z) Π_Z ≤ ∫⁻ x'', etvDist ((K^{*m})(y₀, z, x'')) Π^*_{YZX} ∂Π_{X|Z}(· | z)`. -/
theorem etvDist_marginalZKernel_pow_le_lintegral (m : ℕ) (y₀ : Y) (z : Z) :
    etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ ≤
      ∫⁻ x'', etvDist ((M.outOfOrderKernel ^ m) (y₀, z, x'')) M.twistedJointYZX
        ∂(M.condXGivenZ z) := by
  have : IsProbabilityMeasure ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) := inferInstance
  calc etvDist ((M.marginalZKernel ^ (m + 1)) z) M.marginalZ
      ≤ etvDist ((M.outOfOrderKernel ^ m) ∘ₘ M.initMeasureZ y₀ z) M.twistedJointYZX :=
          M.etvDist_marginalZKernel_pow_le_outOfOrderKernel m y₀ z
    _ ≤ ∫⁻ q, etvDist ((M.outOfOrderKernel ^ m) q) M.twistedJointYZX ∂(M.initMeasureZ y₀ z) :=
          etvDist_comp_le_lintegral_etvDist (M.outOfOrderKernel ^ m) (M.initMeasureZ y₀ z)
            M.twistedJointYZX
    _ = ∫⁻ x'', etvDist ((M.outOfOrderKernel ^ m) (y₀, z, x'')) M.twistedJointYZX
          ∂(M.condXGivenZ z) := by
          unfold initMeasureZ
          rw [lintegral_map
            (f := fun q : Y × Z × X ↦ etvDist ((M.outOfOrderKernel ^ m) q) M.twistedJointYZX)
            (measurable_etvDist_kernel (M.outOfOrderKernel ^ m) M.twistedJointYZX) (by fun_prop)]

omit [MeasurableSpace.CountablyGenerated Z] in
/-- Averaged total-variation bound from the proof of Proposition 2 (line 735 of Jin & Hobert,
2021): for every `m : ℕ` and `(y, z, x) ∈ Y × Z × X`,
`etvDist ((K^{*(m+1)})(y, z, x)) Π^*_{YZX} ≤
∫⁻ y'', etvDist ((K_{XY}^m)(x, y'')) Π_{XY} ∂Π_{Y|XZ}(· | x, z)`. -/
theorem etvDist_outOfOrderKernel_pow_le_lintegral (m : ℕ) (y : Y) (z : Z) (x : X) :
    etvDist ((M.outOfOrderKernel ^ (m + 1)) (y, z, x)) M.twistedJointYZX ≤
      ∫⁻ y'', etvDist ((M.marginalXYKernel ^ m) (x, y'')) M.marginalXY
        ∂(M.condYGivenXZ (x, z)) := by
  have : IsProbabilityMeasure ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) := inferInstance
  calc etvDist ((M.outOfOrderKernel ^ (m + 1)) (y, z, x)) M.twistedJointYZX
      ≤ etvDist ((M.marginalXYKernel ^ m) ∘ₘ M.initMeasureXZ x z) M.marginalXY :=
          M.etvDist_outOfOrderKernel_pow_le_marginalXYKernel m y z x
    _ ≤ ∫⁻ xy, etvDist ((M.marginalXYKernel ^ m) xy) M.marginalXY ∂(M.initMeasureXZ x z) :=
          etvDist_comp_le_lintegral_etvDist (M.marginalXYKernel ^ m) (M.initMeasureXZ x z)
            M.marginalXY
    _ = ∫⁻ y'', etvDist ((M.marginalXYKernel ^ m) (x, y'')) M.marginalXY
          ∂(M.condYGivenXZ (x, z)) := by
          unfold initMeasureXZ
          rw [lintegral_map
            (f := fun xy : X × Y ↦ etvDist ((M.marginalXYKernel ^ m) xy) M.marginalXY)
            (measurable_etvDist_kernel (M.marginalXYKernel ^ m) M.marginalXY) (by fun_prop)]

end AveragedBounds

end ThreeBlockGibbsModel

end

end Papers.arxiv_2110_14611
