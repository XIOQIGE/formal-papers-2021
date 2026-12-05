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

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Block Gibbs, Reversed Block Gibbs, and Out-of-Order Block Gibbs Samplers

This module formalizes the joint three-block target distribution $\Pi(\mathrm{d}x, \mathrm{d}y,
\mathrm{d}z)$ on $\mathsf{X} \times \mathsf{Y} \times \mathsf{Z}$, its marginals and conditional
Markov transition kernels, and the five Markov chains studied in Jin and Hobert (2021,
`arXiv:2110.14611`, Section 1 and Section 2):

1. The block Gibbs sampler $\tilde{\Gamma}$ with transition kernel $K$ on $\mathsf{X} \times
   \mathsf{Y} \times \mathsf{Z}$ and invariant distribution $\Pi$.
2. The out-of-order block Gibbs sampler $\Gamma^*$ with transition kernel $K^*$ on $\mathsf{Y}
   \times \mathsf{Z} \times \mathsf{X}$ and invariant distribution
   $\Pi^*(\mathrm{d}x, \mathrm{d}y, \mathrm{d}z) = \Pi_{X|Z}(\mathrm{d}x \mid z)\,
   \Pi_{YZ}(\mathrm{d}y, \mathrm{d}z)$.
3. The valid reordered block Gibbs sampler with transition kernel $K^\dagger$ on $\mathsf{Z}
   \times \mathsf{X} \times \mathsf{Y}$ and invariant distribution $\Pi$.
4. The $(X, Y)$-marginal Markov chain with transition kernel $K_{XY} = \Pi_{XY|Z} \circ_k
   \Pi_{Z|XY}$ and invariant distribution $\Pi_{XY}$.
5. The $Z$-marginal Markov chain with transition kernel $K_Z = \Pi_{Z|XY} \circ_k \Pi_{XY|Z}$
   and invariant distribution $\Pi_Z$.

## Main declarations

- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel`: target joint probability distribution `Π`
  equipped with conditional Markov kernels `Π_{X|Z}`, `Π_{Y|XZ}`, `Π_{Z|XY}` and disintegration
  laws.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.blockGibbsKernel`: transition kernel $K$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.outOfOrderKernel`: transition kernel $K^*$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.reversedBlockGibbsKernel`: transition kernel
  $K^\dagger$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.marginalXYKernel` and
  `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.marginalZKernel`: marginal kernels $K_{XY}$
  and $K_Z$.
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.outOfOrderKernel_apply_indep_fst`: Remark 1
  (independence of $K^*((y, z, x), \cdot)$ from $y$).
- `Papers.arxiv_2110_14611.ThreeBlockGibbsModel.invariant_outOfOrderKernel`: stationarity of
  $\Pi^*$ under $K^*$.
- `Papers.arxiv_2110_14611.correlatedBoolModel_twistedJoint_ne_joint`: concrete model proving
  $\Pi^* \ne \Pi$ and invalidity of $\Gamma^*$ for $\Pi$.

## Source correspondence

- Zhumengmeng Jin and James P. Hobert, "On the convergence rate of the ``out-of-order'' block
  Gibbs sampler", `arXiv:2110.14611` (2021), Section 1 (Remark 1 and stationarity calculation)
  and Section 2 (setup of $K$, $K_{XY}$, $K_Z$, $K^\dagger$, $K^*$).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2110_14611

public section

section Coordinates

variable {X Y Z : Type*}

/-- Projection `(x, y, z) ↦ (x, y)`. -/
@[expose] def projXY (p : X × Y × Z) : X × Y := (p.1, p.2.1)

/-- Projection `(x, y, z) ↦ (x, z)`. -/
@[expose] def projXZ (p : X × Y × Z) : X × Z := (p.1, p.2.2)

/-- Projection `(x, y, z) ↦ (y, z)`. -/
@[expose] def projYZ (p : X × Y × Z) : Y × Z := (p.2.1, p.2.2)

/-- Projection `(x, y, z) ↦ x`. -/
@[expose] def projX (p : X × Y × Z) : X := p.1

/-- Projection `(x, y, z) ↦ y`. -/
@[expose] def projY (p : X × Y × Z) : Y := p.2.1

/-- Projection `(x, y, z) ↦ z`. -/
@[expose] def projZ (p : X × Y × Z) : Z := p.2.2

/-- Cyclic coordinate permutation `(x, y, z) ↦ (y, z, x)`. -/
@[expose] def xyzToYZX (p : X × Y × Z) : Y × Z × X := (p.2.1, p.2.2, p.1)

/-- Inverse cyclic permutation `(y, z, x) ↦ (x, y, z)`. -/
@[expose] def yzxToXYZ (q : Y × Z × X) : X × Y × Z := (q.2.2, q.1, q.2.1)

/-- Cyclic coordinate permutation `(x, y, z) ↦ (z, x, y)`. -/
@[expose] def xyzToZXY (p : X × Y × Z) : Z × X × Y := (p.2.2, p.1, p.2.1)

/-- Inverse cyclic permutation `(z, x, y) ↦ (x, y, z)`. -/
@[expose] def zxyToXYZ (q : Z × X × Y) : X × Y × Z := (q.2.1, q.2.2, q.1)

@[simp] theorem yzxToXYZ_xyzToYZX (p : X × Y × Z) : yzxToXYZ (xyzToYZX p) = p := rfl

@[simp] theorem xyzToYZX_yzxToXYZ (q : Y × Z × X) : xyzToYZX (yzxToXYZ q) = q := rfl

@[simp] theorem zxyToXYZ_xyzToZXY (p : X × Y × Z) : zxyToXYZ (xyzToZXY p) = p := rfl

@[simp] theorem xyzToZXY_zxyToXYZ (q : Z × X × Y) : xyzToZXY (zxyToXYZ q) = q := rfl

section MeasurableCoords

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

@[fun_prop] theorem measurable_projXY : Measurable (projXY (X := X) (Y := Y) (Z := Z)) := by
  unfold projXY; fun_prop

@[fun_prop] theorem measurable_projXZ : Measurable (projXZ (X := X) (Y := Y) (Z := Z)) := by
  unfold projXZ; fun_prop

@[fun_prop] theorem measurable_projYZ : Measurable (projYZ (X := X) (Y := Y) (Z := Z)) := by
  unfold projYZ; fun_prop

@[fun_prop] theorem measurable_projX : Measurable (projX (X := X) (Y := Y) (Z := Z)) :=
  measurable_fst

@[fun_prop] theorem measurable_projY : Measurable (projY (X := X) (Y := Y) (Z := Z)) := by
  unfold projY; fun_prop

@[fun_prop] theorem measurable_projZ : Measurable (projZ (X := X) (Y := Y) (Z := Z)) := by
  unfold projZ; fun_prop

@[fun_prop] theorem measurable_xyzToYZX : Measurable (xyzToYZX (X := X) (Y := Y) (Z := Z)) := by
  unfold xyzToYZX; fun_prop

@[fun_prop] theorem measurable_yzxToXYZ : Measurable (yzxToXYZ (X := X) (Y := Y) (Z := Z)) := by
  unfold yzxToXYZ; fun_prop

@[fun_prop] theorem measurable_xyzToZXY : Measurable (xyzToZXY (X := X) (Y := Y) (Z := Z)) := by
  unfold xyzToZXY; fun_prop

@[fun_prop] theorem measurable_zxyToXYZ : Measurable (zxyToXYZ (X := X) (Y := Y) (Z := Z)) := by
  unfold zxyToXYZ; fun_prop

end MeasurableCoords

end Coordinates

section Model

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp [measure_univ]⟩

private lemma measurable_lintegral_comp_kernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    (g : α → β) (hg : Measurable g) {f : α → γ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ ∫⁻ c, f a c ∂(κ (g a)) := by
  have h1 : (fun a ↦ ∫⁻ c, f a c ∂(κ (g a))) =
      fun a ↦ ∫⁻ c, f a c ∂((κ.comap g hg) a) := by
    ext a; simp
  rw [h1]
  exact hf.lintegral_kernel_prod_right

/-- A three-component joint probability distribution `Π(dx, dy, dz)` on `X × Y × Z` equipped
with its regular conditional Markov transition kernels `Π_{X|Z}`, `Π_{Y|XZ}`, and `Π_{Z|XY}`. -/
@[ext]
structure ThreeBlockGibbsModel (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] where
  /-- The target joint probability measure `Π` on `X × Y × Z`. -/
  joint : Measure (X × Y × Z)
  /-- `joint` is a probability measure. -/
  isProbabilityMeasure_joint : IsProbabilityMeasure joint := by infer_instance
  /-- Conditional distribution `Π_{X|Z}(dx | z)`. -/
  condXGivenZ : Kernel Z X
  /-- `condXGivenZ` is a Markov kernel. -/
  isMarkovKernel_condXGivenZ : IsMarkovKernel condXGivenZ := by infer_instance
  /-- Conditional distribution `Π_{Y|XZ}(dy | x, z)`. -/
  condYGivenXZ : Kernel (X × Z) Y
  /-- `condYGivenXZ` is a Markov kernel. -/
  isMarkovKernel_condYGivenXZ : IsMarkovKernel condYGivenXZ := by infer_instance
  /-- Conditional distribution `Π_{Z|XY}(dz | x, y)`. -/
  condZGivenXY : Kernel (X × Y) Z
  /-- `condZGivenXY` is a Markov kernel. -/
  isMarkovKernel_condZGivenXY : IsMarkovKernel condZGivenXY := by infer_instance
  /-- Disintegration of the `(X, Z)`-marginal as `Π_Z ⊗ Π_{X|Z}`. -/
  disintegrate_xz :
    ((joint.map projZ) ⊗ₘ condXGivenZ).map Prod.swap = joint.map projXZ
  /-- Disintegration of the joint distribution as `Π_{XZ} ⊗ Π_{Y|XZ}`. -/
  disintegrate_y_xz :
    ((joint.map projXZ) ⊗ₘ condYGivenXZ).map (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) = joint
  /-- Disintegration of the joint distribution as `Π_{XY} ⊗ Π_{Z|XY}`. -/
  disintegrate_z_xy :
    ((joint.map projXY) ⊗ₘ condZGivenXY).map (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2)) = joint

attribute [instance] ThreeBlockGibbsModel.isProbabilityMeasure_joint
  ThreeBlockGibbsModel.isMarkovKernel_condXGivenZ
  ThreeBlockGibbsModel.isMarkovKernel_condYGivenXZ
  ThreeBlockGibbsModel.isMarkovKernel_condZGivenXY

namespace ThreeBlockGibbsModel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (M : ThreeBlockGibbsModel X Y Z)

/-- The `(X, Y)`-marginal distribution `Π_{XY}`. -/
@[expose] noncomputable def marginalXY : Measure (X × Y) := M.joint.map projXY

/-- Unfolding lemma for `marginalXY`. -/
theorem marginalXY_def : M.marginalXY = M.joint.map projXY := rfl

/-- The `(X, Z)`-marginal distribution `Π_{XZ}`. -/
@[expose] noncomputable def marginalXZ : Measure (X × Z) := M.joint.map projXZ

/-- Unfolding lemma for `marginalXZ`. -/
theorem marginalXZ_def : M.marginalXZ = M.joint.map projXZ := rfl

/-- The `(Y, Z)`-marginal distribution `Π_{YZ}`. -/
@[expose] noncomputable def marginalYZ : Measure (Y × Z) := M.joint.map projYZ

/-- Unfolding lemma for `marginalYZ`. -/
theorem marginalYZ_def : M.marginalYZ = M.joint.map projYZ := rfl

/-- The `X`-marginal distribution `Π_X`. -/
@[expose] noncomputable def marginalX : Measure X := M.joint.map projX

/-- Unfolding lemma for `marginalX`. -/
theorem marginalX_def : M.marginalX = M.joint.map projX := rfl

/-- The `Y`-marginal distribution `Π_Y`. -/
@[expose] noncomputable def marginalY : Measure Y := M.joint.map projY

/-- Unfolding lemma for `marginalY`. -/
theorem marginalY_def : M.marginalY = M.joint.map projY := rfl

/-- The `Z`-marginal distribution `Π_Z`. -/
@[expose] noncomputable def marginalZ : Measure Z := M.joint.map projZ

/-- Unfolding lemma for `marginalZ`. -/
theorem marginalZ_def : M.marginalZ = M.joint.map projZ := rfl

instance : IsProbabilityMeasure M.marginalXY :=
  isProbabilityMeasure_map_of_measurable M.joint measurable_projXY
instance : IsProbabilityMeasure M.marginalXZ :=
  isProbabilityMeasure_map_of_measurable M.joint measurable_projXZ
instance : IsProbabilityMeasure M.marginalYZ :=
  isProbabilityMeasure_map_of_measurable M.joint measurable_projYZ
instance : IsProbabilityMeasure M.marginalX :=
  isProbabilityMeasure_map_of_measurable M.joint measurable_projX
instance : IsProbabilityMeasure M.marginalY :=
  isProbabilityMeasure_map_of_measurable M.joint measurable_projY
instance : IsProbabilityMeasure M.marginalZ :=
  isProbabilityMeasure_map_of_measurable M.joint measurable_projZ

/-- The sequential conditional kernel `Π_{XY|Z}(dx, dy | z) = Π_{Y|XZ}(dy | x, z) Π_{X|Z}(dx | z)`
used in the block Gibbs sampler. -/
@[expose] noncomputable def condXYGivenZ : Kernel Z (X × Y) :=
  M.condXGivenZ ⊗ₖ (M.condYGivenXZ.comap Prod.swap measurable_swap)

instance : IsMarkovKernel M.condXYGivenZ := by
  unfold condXYGivenZ; infer_instance

/-- `lintegral` evaluation of `condXYGivenZ`. -/
theorem lintegral_condXYGivenZ (z : Z) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ xy, f xy ∂(M.condXYGivenZ z) =
      ∫⁻ x, ∫⁻ y, f (x, y) ∂(M.condYGivenXZ (x, z)) ∂(M.condXGivenZ z) := by
  rw [condXYGivenZ, Kernel.lintegral_compProd _ _ _ hf]
  rfl

/-- Disintegration of `M.joint` as `Π_Z ⊗ Π_{XY|Z}`. -/
theorem disintegrate_xy_z :
    (M.marginalZ ⊗ₘ M.condXYGivenZ).map (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1)) = M.joint := by
  symm
  calc M.joint
      = (M.marginalXZ ⊗ₘ M.condYGivenXZ).map (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) :=
          M.disintegrate_y_xz.symm
    _ = (((M.marginalZ ⊗ₘ M.condXGivenZ).map Prod.swap) ⊗ₘ M.condYGivenXZ).map
          (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) := by
          have hxz : M.marginalXZ = (M.marginalZ ⊗ₘ M.condXGivenZ).map Prod.swap :=
            M.disintegrate_xz.symm
          rw [hxz]
    _ = (M.marginalZ ⊗ₘ M.condXYGivenZ).map (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1)) := by
          refine Measure.ext fun s hs ↦ ?_
          let ind : X × Y × Z → ℝ≥0∞ := s.indicator 1
          have hind : Measurable ind := measurable_const.indicator hs
          rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs,
            ← lintegral_indicator_one (hs.preimage (by fun_prop)),
            ← lintegral_indicator_one (hs.preimage (by fun_prop))]
          have heq1 : ∀ p : (X × Z) × Y,
              ((fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) ⁻¹' s).indicator 1 p =
                ind (p.1.1, p.2, p.1.2) := fun _ ↦ rfl
          have heq2 : ∀ p : Z × (X × Y),
              ((fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1)) ⁻¹' s).indicator 1 p =
                ind (p.2.1, p.2.2, p.1) := fun _ ↦ rfl
          simp_rw [heq1, heq2]
          rw [Measure.lintegral_compProd (f := fun p : (X × Z) × Y ↦ ind (p.1.1, p.2, p.1.2))
              (by fun_prop),
            Measure.lintegral_compProd (f := fun p : Z × (X × Y) ↦ ind (p.2.1, p.2.2, p.1))
              (by fun_prop),
            lintegral_map (f := fun xz : X × Z ↦ ∫⁻ y, ind (xz.1, y, xz.2) ∂(M.condYGivenXZ xz))
              (by fun_prop) measurable_swap]
          have hswap : ∀ a : Z × X, a.swap = (a.2, a.1) := fun _ ↦ rfl
          simp_rw [hswap]
          rw [Measure.lintegral_compProd
            (f := fun zx : Z × X ↦ ∫⁻ y, ind (zx.2, y, zx.1) ∂(M.condYGivenXZ (zx.2, zx.1)))
            (measurable_lintegral_comp_kernel M.condYGivenXZ
              (fun zx : Z × X ↦ (zx.2, zx.1)) (by fun_prop)
              (f := fun (zx : Z × X) (y : Y) ↦ ind (zx.2, y, zx.1)) (by fun_prop))]
          congr 1 with z
          rw [M.lintegral_condXYGivenZ z (f := fun xy : X × Y ↦ ind (xy.1, xy.2, z)) (by fun_prop)]

/-- Pushing `Π_Z` forward by `Π_{XY|Z}` yields `Π_{XY}`. -/
theorem condXYGivenZ_comp_marginalZ : M.condXYGivenZ ∘ₘ M.marginalZ = M.marginalXY := by
  calc M.condXYGivenZ ∘ₘ M.marginalZ
      = (M.marginalZ ⊗ₘ M.condXYGivenZ).snd := (Measure.snd_compProd _ _).symm
    _ = ((M.marginalZ ⊗ₘ M.condXYGivenZ).map
          (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1))).map projXY := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = M.marginalXY := by rw [M.disintegrate_xy_z]; rfl

/-- Pushing `Π_{XY}` forward by `Π_{Z|XY}` yields `Π_Z`. -/
theorem condZGivenXY_comp_marginalXY : M.condZGivenXY ∘ₘ M.marginalXY = M.marginalZ := by
  calc M.condZGivenXY ∘ₘ M.marginalXY
      = (M.marginalXY ⊗ₘ M.condZGivenXY).snd := (Measure.snd_compProd _ _).symm
    _ = ((M.marginalXY ⊗ₘ M.condZGivenXY).map
          (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))).map projZ := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = M.marginalZ := by
          have hz : ((M.marginalXY ⊗ₘ M.condZGivenXY).map
              (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))) = M.joint := M.disintegrate_z_xy
          rw [hz]; rfl

/-- Marginalizing `Π_{XY} ⊗ Π_{Z|XY}` onto `(Y, Z)` yields `Π_{YZ}`. -/
theorem marginalYZ_eq_map_compProd :
    (M.marginalXY ⊗ₘ M.condZGivenXY).map (fun p : (X × Y) × Z ↦ (p.1.2, p.2)) = M.marginalYZ := by
  calc (M.marginalXY ⊗ₘ M.condZGivenXY).map (fun p : (X × Y) × Z ↦ (p.1.2, p.2))
      = ((M.marginalXY ⊗ₘ M.condZGivenXY).map
          (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))).map projYZ := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = M.marginalYZ := by
          have hz : ((M.marginalXY ⊗ₘ M.condZGivenXY).map
              (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))) = M.joint := M.disintegrate_z_xy
          rw [hz]; rfl

/-- Marginalizing `Π_{XZ} ⊗ Π_{Y|XZ}` onto `(X, Y)` yields `Π_{XY}`. -/
theorem marginalXY_eq_map_compProd :
    (M.marginalXZ ⊗ₘ M.condYGivenXZ).map (fun p : (X × Z) × Y ↦ (p.1.1, p.2)) = M.marginalXY := by
  calc (M.marginalXZ ⊗ₘ M.condYGivenXZ).map (fun p : (X × Z) × Y ↦ (p.1.1, p.2))
      = ((M.marginalXZ ⊗ₘ M.condYGivenXZ).map
          (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2))).map projXY := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    _ = M.marginalXY := by
          have hy : ((M.marginalXZ ⊗ₘ M.condYGivenXZ).map
              (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2))) = M.joint := M.disintegrate_y_xz
          rw [hy]; rfl

/-- The invariant probability distribution `Π^*(dx, dy, dz) = Π_{X|Z}(dx | z) Π_{YZ}(dy, dz)`
of the out-of-order block Gibbs sampler on `X × Y × Z`. -/
@[expose] noncomputable def twistedJoint : Measure (X × Y × Z) :=
  (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
    (fun p : (Y × Z) × X ↦ (p.2, p.1.1, p.1.2))

/-- Unfolding lemma for `twistedJoint`. -/
theorem twistedJoint_def :
    M.twistedJoint = (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
      (fun p : (Y × Z) × X ↦ (p.2, p.1.1, p.1.2)) := rfl

/-- `Π^*` expressed in the `(Y, Z, X)` state coordinates of `outOfOrderKernel`. -/
@[expose] noncomputable def twistedJointYZX : Measure (Y × Z × X) :=
  M.twistedJoint.map xyzToYZX

/-- Unfolding lemma for `twistedJointYZX`. -/
theorem twistedJointYZX_def : M.twistedJointYZX = M.twistedJoint.map xyzToYZX := rfl

/-- `Π` expressed in the `(Y, Z, X)` state coordinates. -/
@[expose] noncomputable def jointYZX : Measure (Y × Z × X) :=
  M.joint.map xyzToYZX

/-- Unfolding lemma for `jointYZX`. -/
theorem jointYZX_def : M.jointYZX = M.joint.map xyzToYZX := rfl

/-- `Π` expressed in the `(Z, X, Y)` state coordinates of `reversedBlockGibbsKernel`. -/
@[expose] noncomputable def jointZXY : Measure (Z × X × Y) :=
  M.joint.map xyzToZXY

/-- Unfolding lemma for `jointZXY`. -/
theorem jointZXY_def : M.jointZXY = M.joint.map xyzToZXY := rfl

instance : IsProbabilityMeasure M.twistedJoint :=
  isProbabilityMeasure_map_of_measurable _ (by fun_prop)
instance : IsProbabilityMeasure M.twistedJointYZX :=
  isProbabilityMeasure_map_of_measurable _ measurable_xyzToYZX
instance : IsProbabilityMeasure M.jointYZX :=
  isProbabilityMeasure_map_of_measurable _ measurable_xyzToYZX
instance : IsProbabilityMeasure M.jointZXY :=
  isProbabilityMeasure_map_of_measurable _ measurable_xyzToZXY

/-- Alternative characterization of `Π^*` on `Y × Z × X` via `Π_{XY}`:
`Π^*(dy', dz', dx') = ∫_X Π_{X|Z}(dx' | z') Π_{Z|XY}(dz' | x'', y') Π_{XY}(dx'', dy')`. -/
theorem lintegral_twistedJointYZX {f : Y × Z × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂M.twistedJointYZX =
      ∫⁻ xy, ∫⁻ z', ∫⁻ x', f (xy.2, z', x') ∂(M.condXGivenZ z')
        ∂(M.condZGivenXY xy) ∂M.marginalXY := by
  have h1 : M.twistedJointYZX =
      (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
        (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2)) := by
    rw [twistedJointYZX, twistedJoint, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hf2 : Measurable (fun yz : Y × Z ↦ ∫⁻ x', f (yz.1, yz.2, x') ∂(M.condXGivenZ yz.2)) :=
    measurable_lintegral_comp_kernel M.condXGivenZ Prod.snd measurable_snd
      (f := fun (yz : Y × Z) (x' : X) ↦ f (yz.1, yz.2, x')) (by fun_prop)
  rw [h1, lintegral_map (f := f) hf (by fun_prop),
    Measure.lintegral_compProd (f := fun p : (Y × Z) × X ↦ f (p.1.1, p.1.2, p.2)) (by fun_prop)]
  simp only [Kernel.comap_apply]
  rw [← M.marginalYZ_eq_map_compProd,
    lintegral_map (f := fun yz : Y × Z ↦ ∫⁻ x', f (yz.1, yz.2, x') ∂(M.condXGivenZ yz.2))
      hf2 (by fun_prop),
    Measure.lintegral_compProd
      (f := fun p : (X × Y) × Z ↦ ∫⁻ x', f (p.1.2, p.2, x') ∂(M.condXGivenZ p.2))
      (hf2.comp (by fun_prop : Measurable fun p : (X × Y) × Z ↦ (p.1.2, p.2)))]

/-- Transition kernel `K` of the block Gibbs sampler `Γ̃` on `X × Y × Z`:
`K((x, y, z), (dx', dy', dz')) = Π_{Z|XY}(dz' | x', y') Π_{XY|Z}(dx', dy' | z)`. -/
@[expose] noncomputable def blockGibbsKernel : Kernel (X × Y × Z) (X × Y × Z) :=
  ((M.condXYGivenZ.comap projZ measurable_projZ) ⊗ₖ
    (M.condZGivenXY.comap Prod.snd measurable_snd)).map
      (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2))

/-- Transition kernel `K^*` of the out-of-order block Gibbs sampler `Γ^*` on `Y × Z × X`:
`K^*((y, z, x), (dy', dz', dx')) = Π_{X|Z}(dx' | z') Π_{Z|XY}(dz' | x, y') Π_{Y|XZ}(dy' | x, z)`. -/
@[expose] noncomputable def outOfOrderKernel : Kernel (Y × Z × X) (Y × Z × X) :=
  (((M.condYGivenXZ.comap (fun q : Y × Z × X ↦ (q.2.2, q.2.1)) (by fun_prop)) ⊗ₖ
    (M.condZGivenXY.comap (fun p : (Y × Z × X) × Y ↦ (p.1.2.2, p.2)) (by fun_prop))) ⊗ₖ
    (M.condXGivenZ.comap (fun p : (Y × Z × X) × (Y × Z) ↦ p.2.2) (by fun_prop))).map
      (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2))

/-- Transition kernel `K^†` of the valid reordered block Gibbs sampler on `Z × X × Y`:
`K^†((z, x, y), (dz', dx', dy')) = Π_{XY|Z}(dx', dy' | z') Π_{Z|XY}(dz' | x, y)`. -/
@[expose] noncomputable def reversedBlockGibbsKernel : Kernel (Z × X × Y) (Z × X × Y) :=
  ((M.condZGivenXY.comap (fun q : Z × X × Y ↦ q.2) (by fun_prop)) ⊗ₖ
    (M.condXYGivenZ.comap Prod.snd measurable_snd)).map
      (fun p : Z × (X × Y) ↦ (p.1, p.2.1, p.2.2))

/-- Transition kernel `K_{XY}` of the `(X, Y)`-marginal chain on `X × Y`. -/
@[expose] noncomputable def marginalXYKernel : Kernel (X × Y) (X × Y) :=
  M.condXYGivenZ ∘ₖ M.condZGivenXY

/-- Unfolding lemma for `marginalXYKernel`. -/
theorem marginalXYKernel_def : M.marginalXYKernel = M.condXYGivenZ ∘ₖ M.condZGivenXY := rfl

/-- Transition kernel `K_Z` of the `Z`-marginal chain on `Z`. -/
@[expose] noncomputable def marginalZKernel : Kernel Z Z :=
  M.condZGivenXY ∘ₖ M.condXYGivenZ

/-- Unfolding lemma for `marginalZKernel`. -/
theorem marginalZKernel_def : M.marginalZKernel = M.condZGivenXY ∘ₖ M.condXYGivenZ := rfl

instance : IsMarkovKernel M.blockGibbsKernel :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

instance : IsMarkovKernel M.outOfOrderKernel :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

instance : IsMarkovKernel M.reversedBlockGibbsKernel :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

instance : IsMarkovKernel M.marginalXYKernel := by
  unfold marginalXYKernel; infer_instance

instance : IsMarkovKernel M.marginalZKernel := by
  unfold marginalZKernel; infer_instance

/-- `lintegral` evaluation of `blockGibbsKernel`. -/
theorem lintegral_blockGibbsKernel (p : X × Y × Z) {f : X × Y × Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p', f p' ∂(M.blockGibbsKernel p) =
      ∫⁻ xy, ∫⁻ z', f (xy.1, xy.2, z') ∂(M.condZGivenXY xy) ∂(M.condXYGivenZ p.2.2) := by
  rw [blockGibbsKernel, Kernel.map_apply _ (by fun_prop), lintegral_map (f := f) hf (by fun_prop),
    Kernel.lintegral_compProd (f := fun a : (X × Y) × Z ↦ f (a.1.1, a.1.2, a.2))
      _ _ _ (by fun_prop)]
  rfl

/-- `lintegral` evaluation of `outOfOrderKernel`. -/
theorem lintegral_outOfOrderKernel (q : Y × Z × X) {f : Y × Z × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q', f q' ∂(M.outOfOrderKernel q) =
      ∫⁻ y', ∫⁻ z', ∫⁻ x', f (y', z', x') ∂(M.condXGivenZ z')
        ∂(M.condZGivenXY (q.2.2, y')) ∂(M.condYGivenXZ (q.2.2, q.2.1)) := by
  have hf2 : Measurable (fun yz : Y × Z ↦ ∫⁻ x', f (yz.1, yz.2, x') ∂(M.condXGivenZ yz.2)) :=
    measurable_lintegral_comp_kernel M.condXGivenZ Prod.snd measurable_snd
      (f := fun (yz : Y × Z) (x' : X) ↦ f (yz.1, yz.2, x')) (by fun_prop)
  rw [outOfOrderKernel, Kernel.map_apply _ (by fun_prop), lintegral_map (f := f) hf (by fun_prop),
    Kernel.lintegral_compProd
      (f := fun a : (Y × Z) × X ↦ f (a.1.1, a.1.2, a.2)) _ _ _ (by fun_prop)]
  simp only [Kernel.comap_apply]
  rw [Kernel.lintegral_compProd
      (f := fun yz : Y × Z ↦ ∫⁻ x', f (yz.1, yz.2, x') ∂(M.condXGivenZ yz.2)) _ _ _ hf2]
  rfl

/-- `lintegral` evaluation of `reversedBlockGibbsKernel`. -/
theorem lintegral_reversedBlockGibbsKernel (q : Z × X × Y) {f : Z × X × Y → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q', f q' ∂(M.reversedBlockGibbsKernel q) =
      ∫⁻ z', ∫⁻ xy', f (z', xy'.1, xy'.2) ∂(M.condXYGivenZ z') ∂(M.condZGivenXY q.2) := by
  rw [reversedBlockGibbsKernel, Kernel.map_apply _ (by fun_prop),
    lintegral_map (f := f) hf (by fun_prop),
    Kernel.lintegral_compProd (f := fun a : Z × (X × Y) ↦ f (a.1, a.2.1, a.2.2))
      _ _ _ (by fun_prop)]
  rfl

/-- Remark 1 of Jin & Hobert (2021): `K^*((y, z, x), ·)` does not depend on `y`. -/
theorem outOfOrderKernel_apply_indep_fst (y₁ y₂ : Y) (z : Z) (x : X) :
    M.outOfOrderKernel (y₁, z, x) = M.outOfOrderKernel (y₂, z, x) := by
  refine Measure.ext fun s hs ↦ ?_
  calc M.outOfOrderKernel (y₁, z, x) s
      = ∫⁻ q, s.indicator 1 q ∂(M.outOfOrderKernel (y₁, z, x)) := (lintegral_indicator_one hs).symm
    _ = ∫⁻ y', ∫⁻ z', ∫⁻ x', s.indicator 1 (y', z', x') ∂(M.condXGivenZ z')
          ∂(M.condZGivenXY (x, y')) ∂(M.condYGivenXZ (x, z)) :=
        M.lintegral_outOfOrderKernel (y₁, z, x) (measurable_const.indicator hs)
    _ = ∫⁻ q, s.indicator 1 q ∂(M.outOfOrderKernel (y₂, z, x)) :=
        (M.lintegral_outOfOrderKernel (y₂, z, x) (measurable_const.indicator hs)).symm
    _ = M.outOfOrderKernel (y₂, z, x) s := lintegral_indicator_one hs

/-- The target distribution `Π` is invariant for the block Gibbs sampler `K`. -/
theorem invariant_blockGibbsKernel : M.blockGibbsKernel.Invariant M.joint := by
  rw [Kernel.Invariant]
  refine Measure.ext fun s hs ↦ ?_
  let ind : X × Y × Z → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  have h1 : ∀ p : X × Y × Z, M.blockGibbsKernel p s =
      ∫⁻ xy, ∫⁻ z', ind (xy.1, xy.2, z') ∂(M.condZGivenXY xy) ∂(M.condXYGivenZ p.2.2) := by
    intro p
    rw [← lintegral_indicator_one hs, M.lintegral_blockGibbsKernel p hind]
  simp_rw [h1]
  have hind2 : Measurable (fun xy : X × Y ↦ ∫⁻ z', ind (xy.1, xy.2, z') ∂(M.condZGivenXY xy)) := by
    fun_prop
  have h2 : ∫⁻ p, (∫⁻ xy, ∫⁻ z', ind (xy.1, xy.2, z')
      ∂(M.condZGivenXY xy) ∂(M.condXYGivenZ p.2.2)) ∂M.joint =
      ∫⁻ z, (∫⁻ xy, ∫⁻ z', ind (xy.1, xy.2, z')
        ∂(M.condZGivenXY xy) ∂(M.condXYGivenZ z)) ∂M.marginalZ := by
    rw [marginalZ, lintegral_map
      (f := fun z : Z ↦ ∫⁻ xy, ∫⁻ z', ind (xy.1, xy.2, z')
        ∂(M.condZGivenXY xy) ∂(M.condXYGivenZ z))
      (by fun_prop) measurable_projZ]
    rfl
  have hz : (M.marginalXY ⊗ₘ M.condZGivenXY).map (fun p : (X × Y) × Z ↦ (p.1.1, p.1.2, p.2)) =
      M.joint := M.disintegrate_z_xy
  rw [h2, ← Measure.lintegral_compProd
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

/-- Stationarity of `Π^*` under the out-of-order block Gibbs kernel `K^*`
(Section 1, lines 196–213 of Jin & Hobert, 2021). -/
theorem invariant_outOfOrderKernel : M.outOfOrderKernel.Invariant M.twistedJointYZX := by
  rw [Kernel.Invariant]
  refine Measure.ext fun s hs ↦ ?_
  let ind : Y × Z × X → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  have h1 : ∀ q : Y × Z × X, M.outOfOrderKernel q s =
      ∫⁻ y', ∫⁻ z', ∫⁻ x', ind (y', z', x') ∂(M.condXGivenZ z')
        ∂(M.condZGivenXY (q.2.2, y')) ∂(M.condYGivenXZ (q.2.2, q.2.1)) := by
    intro q
    rw [← lintegral_indicator_one hs, M.lintegral_outOfOrderKernel q hind]
  simp_rw [h1]
  let g : X × Y → ℝ≥0∞ := fun xy ↦
    ∫⁻ z', ∫⁻ x', ind (xy.2, z', x') ∂(M.condXGivenZ z') ∂(M.condZGivenXY xy)
  have hg : Measurable g :=
    measurable_lintegral_comp_kernel M.condZGivenXY id measurable_id
      (f := fun (xy : X × Y) (z' : Z) ↦ ∫⁻ x', ind (xy.2, z', x') ∂(M.condXGivenZ z'))
      (measurable_lintegral_comp_kernel M.condXGivenZ Prod.snd measurable_snd
        (f := fun (p : (X × Y) × Z) (x' : X) ↦ ind (p.1.2, p.2, x')) (by fun_prop))
  have step1 : ∫⁻ q, ∫⁻ y', g (q.2.2, y') ∂(M.condYGivenXZ (q.2.2, q.2.1)) ∂M.twistedJointYZX =
      ∫⁻ p : (Y × Z) × X, ∫⁻ y', g (p.2, y') ∂(M.condYGivenXZ (p.2, p.1.2))
        ∂(M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)) := by
    have hmap : M.twistedJointYZX =
        (M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)).map
          (fun p : (Y × Z) × X ↦ (p.1.1, p.1.2, p.2)) := by
      rw [twistedJointYZX, twistedJoint, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have hmeas : Measurable (fun q : Y × Z × X ↦
        ∫⁻ y', g (q.2.2, y') ∂(M.condYGivenXZ (q.2.2, q.2.1))) :=
      measurable_lintegral_comp_kernel M.condYGivenXZ
        (fun q : Y × Z × X ↦ (q.2.2, q.2.1)) (by fun_prop)
        (f := fun (q : Y × Z × X) (y' : Y) ↦ g (q.2.2, y')) (by fun_prop)
    rw [hmap, lintegral_map (f := fun q : Y × Z × X ↦
        ∫⁻ y', g (q.2.2, y') ∂(M.condYGivenXZ (q.2.2, q.2.1))) hmeas (by fun_prop)]
  have step2 : ∫⁻ p : (Y × Z) × X, ∫⁻ y', g (p.2, y') ∂(M.condYGivenXZ (p.2, p.1.2))
      ∂(M.marginalYZ ⊗ₘ (M.condXGivenZ.comap Prod.snd measurable_snd)) =
      ∫⁻ xz, ∫⁻ y', g (xz.1, y') ∂(M.condYGivenXZ xz) ∂M.marginalXZ := by
    let h : X × Z → ℝ≥0∞ := fun xz ↦ ∫⁻ y', g (xz.1, y') ∂(M.condYGivenXZ xz)
    have hh : Measurable h := by dsimp only [h]; fun_prop
    have hh_z : Measurable (fun z : Z ↦ ∫⁻ x, h (x, z) ∂(M.condXGivenZ z)) :=
      (by unfold Function.uncurry; fun_prop :
        Measurable (Function.uncurry fun (z : Z) (x : X) ↦ h (x, z))).lintegral_kernel_prod_right
    rw [Measure.lintegral_compProd (f := fun p : (Y × Z) × X ↦ h (p.2, p.1.2)) (by fun_prop)]
    simp only [Kernel.comap_apply]
    rw [← lintegral_map (f := fun z : Z ↦ ∫⁻ x, h (x, z) ∂(M.condXGivenZ z))
      hh_z measurable_snd]
    have hsnd : M.marginalYZ.map Prod.snd = M.marginalZ := by
      rw [marginalYZ, Measure.map_map measurable_snd measurable_projYZ]; rfl
    have hxz : (M.marginalZ ⊗ₘ M.condXGivenZ).map Prod.swap = M.marginalXZ := M.disintegrate_xz
    rw [hsnd, ← Measure.lintegral_compProd (f := fun zx : Z × X ↦ h (zx.2, zx.1)) (by fun_prop),
      ← hxz, lintegral_map (f := h) hh measurable_swap]
    rfl
  have step3 : ∫⁻ xz, ∫⁻ y', g (xz.1, y') ∂(M.condYGivenXZ xz) ∂M.marginalXZ =
      ∫⁻ xy, g xy ∂M.marginalXY := by
    have hy : (M.marginalXZ ⊗ₘ M.condYGivenXZ).map
        (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2)) = M.joint := M.disintegrate_y_xz
    rw [← Measure.lintegral_compProd (f := fun p : (X × Z) × Y ↦ g (p.1.1, p.2)) (by fun_prop)]
    calc ∫⁻ p : (X × Z) × Y, g (p.1.1, p.2) ∂(M.marginalXZ ⊗ₘ M.condYGivenXZ)
        = ∫⁻ p : X × Y × Z, g (projXY p)
            ∂((M.marginalXZ ⊗ₘ M.condYGivenXZ).map
              (fun p : (X × Z) × Y ↦ (p.1.1, p.2, p.1.2))) := by
            rw [lintegral_map (f := fun p : X × Y × Z ↦ g (projXY p)) (by fun_prop) (by fun_prop)]
            rfl
      _ = ∫⁻ p : X × Y × Z, g (projXY p) ∂M.joint := by rw [hy]
      _ = ∫⁻ xy, g xy ∂M.marginalXY := by
            rw [marginalXY, lintegral_map (f := g) hg measurable_projXY]
  rw [step1, step2, step3, M.lintegral_twistedJointYZX hind]

/-- Stationarity of `Π` (in `(Z, X, Y)` coordinates) under `K^†`. -/
theorem invariant_reversedBlockGibbsKernel :
    M.reversedBlockGibbsKernel.Invariant M.jointZXY := by
  rw [Kernel.Invariant]
  refine Measure.ext fun s hs ↦ ?_
  let ind : Z × X × Y → ℝ≥0∞ := s.indicator 1
  have hind : Measurable ind := measurable_const.indicator hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), ← lintegral_indicator_one hs]
  have h1 : ∀ q : Z × X × Y, M.reversedBlockGibbsKernel q s =
      ∫⁻ z', ∫⁻ xy', ind (z', xy'.1, xy'.2) ∂(M.condXYGivenZ z') ∂(M.condZGivenXY q.2) := by
    intro q
    rw [← lintegral_indicator_one hs, M.lintegral_reversedBlockGibbsKernel q hind]
  simp_rw [h1]
  have hind2 : Measurable (fun z : Z ↦ ∫⁻ xy', ind (z, xy'.1, xy'.2) ∂(M.condXYGivenZ z)) := by
    fun_prop
  have h2 : ∫⁻ q, (∫⁻ z', ∫⁻ xy', ind (z', xy'.1, xy'.2)
      ∂(M.condXYGivenZ z') ∂(M.condZGivenXY q.2)) ∂M.jointZXY =
      ∫⁻ xy, (∫⁻ z', ∫⁻ xy', ind (z', xy'.1, xy'.2)
        ∂(M.condXYGivenZ z') ∂(M.condZGivenXY xy)) ∂M.marginalXY := by
    rw [jointZXY, lintegral_map
        (f := fun q : Z × X × Y ↦ ∫⁻ z', ∫⁻ xy', ind (z', xy'.1, xy'.2)
          ∂(M.condXYGivenZ z') ∂(M.condZGivenXY q.2))
        (by fun_prop) measurable_xyzToZXY,
      marginalXY, lintegral_map
        (f := fun xy : X × Y ↦ ∫⁻ z', ∫⁻ xy', ind (z', xy'.1, xy'.2)
          ∂(M.condXYGivenZ z') ∂(M.condZGivenXY xy))
        (by fun_prop) measurable_projXY]
    rfl
  have hxy : (M.marginalZ ⊗ₘ M.condXYGivenZ).map
      (fun p : Z × (X × Y) ↦ (p.2.1, p.2.2, p.1)) = M.joint := M.disintegrate_xy_z
  rw [h2, ← Measure.lintegral_compProd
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
          rw [jointZXY, lintegral_map (f := ind) hind measurable_xyzToZXY]

/-- Stationarity of `Π_{XY}` under `K_{XY}`. -/
theorem invariant_marginalXYKernel : M.marginalXYKernel.Invariant M.marginalXY := by
  rw [Kernel.Invariant, marginalXYKernel, ← Measure.comp_assoc,
    M.condZGivenXY_comp_marginalXY, M.condXYGivenZ_comp_marginalZ]

/-- Stationarity of `Π_Z` under `K_Z`. -/
theorem invariant_marginalZKernel : M.marginalZKernel.Invariant M.marginalZ := by
  rw [Kernel.Invariant, marginalZKernel, ← Measure.comp_assoc,
    M.condXYGivenZ_comp_marginalZ, M.condZGivenXY_comp_marginalXY]

end ThreeBlockGibbsModel

end Model

section Counterexample

/-- Concrete correlated joint distribution on `Bool × Bool × Bool` where `Z = false` almost
surely and `(X, Y)` takes values `(false, false)` and `(true, true)` with probability `1/2` each.
This realizes a non-degenerate three-block Gibbs model in which `Π^* ≠ Π` and `Γ^*` does not
preserve `Π` (Jin & Hobert, 2021, Section 1). -/
noncomputable def correlatedBoolModel : ThreeBlockGibbsModel Bool Bool Bool where
  joint :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (false, false, false) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (true, true, false)
  isProbabilityMeasure_joint := by
    constructor
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  condXGivenZ :=
    Kernel.const Bool (ENNReal.ofReal (1 / 2) • Measure.dirac false +
      ENNReal.ofReal (1 / 2) • Measure.dirac true)
  isMarkovKernel_condXGivenZ := by
    constructor
    intro _
    constructor
    simp only [Kernel.const_apply, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  condYGivenXZ := Kernel.deterministic Prod.fst measurable_fst
  condZGivenXY := Kernel.const (Bool × Bool) (Measure.dirac false)
  disintegrate_xz := by
    refine Measure.ext fun s hs ↦ ?_
    let ind : Bool × Bool → ℝ≥0∞ := s.indicator 1
    have hind : Measurable ind := measurable_const.indicator hs
    rw [Measure.map_apply measurable_swap hs,
      ← lintegral_indicator_one (hs.preimage measurable_swap)]
    have heq : ∀ p : Bool × Bool, (Prod.swap ⁻¹' s).indicator 1 p = ind p.swap := fun _ ↦ rfl
    simp_rw [heq]
    rw [Measure.lintegral_compProd (f := fun p : Bool × Bool ↦ ind p.swap) (by fun_prop)]
    simp only [Prod.swap_prod_mk]
    let κ : Kernel Bool Bool := Kernel.const Bool
      (ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true)
    rw [lintegral_map (f := fun a : Bool ↦ ∫⁻ b : Bool, ind (b, a) ∂(κ a))
      (by fun_prop) measurable_projZ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp only [κ, Kernel.const_apply, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, Measure.map_apply measurable_projXZ hs, add_apply, smul_apply,
      Measure.dirac_apply' _ (hs.preimage measurable_projXZ), projZ, smul_eq_mul]
    have h1 : (projXZ ⁻¹' s).indicator 1 (false, false, false) = ind (false, false) := rfl
    have h2 : (projXZ ⁻¹' s).indicator 1 (true, true, false) = ind (true, false) := rfl
    have hhalf : ENNReal.ofReal (1 / 2) * 2 = 1 := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    simp only [h1, h2]
    calc ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2) * ind (false, false) +
          ENNReal.ofReal (1 / 2) * ind (true, false)) +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2) * ind (false, false) +
          ENNReal.ofReal (1 / 2) * ind (true, false))
        = (ENNReal.ofReal (1 / 2) * 2) * (ENNReal.ofReal (1 / 2) * ind (false, false) +
            ENNReal.ofReal (1 / 2) * ind (true, false)) := by ring
      _ = ENNReal.ofReal (1 / 2) * ind (false, false) +
            ENNReal.ofReal (1 / 2) * ind (true, false) := by rw [hhalf, one_mul]
  disintegrate_y_xz := by
    refine Measure.ext fun s hs ↦ ?_
    let ind : Bool × Bool × Bool → ℝ≥0∞ := s.indicator 1
    have hind : Measurable ind := measurable_const.indicator hs
    rw [Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (hs.preimage (by fun_prop))]
    have heq : ∀ p : (Bool × Bool) × Bool,
        ((fun p : (Bool × Bool) × Bool ↦ (p.1.1, p.2, p.1.2)) ⁻¹' s).indicator 1 p =
          ind (p.1.1, p.2, p.1.2) := fun _ ↦ rfl
    simp_rw [heq]
    rw [Measure.lintegral_compProd (f := fun p : (Bool × Bool) × Bool ↦ ind (p.1.1, p.2, p.1.2))
        (by fun_prop)]
    let κ : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.fst measurable_fst
    rw [lintegral_map
      (f := fun a : Bool × Bool ↦ ∫⁻ b : Bool, ind (a.1, b, a.2) ∂(κ a))
      (by fun_prop) measurable_projXZ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp only [κ, Kernel.deterministic_apply, lintegral_dirac, add_apply, smul_apply,
      Measure.dirac_apply' _ hs, projXZ, ind, smul_eq_mul]
  disintegrate_z_xy := by
    refine Measure.ext fun s hs ↦ ?_
    let ind : Bool × Bool × Bool → ℝ≥0∞ := s.indicator 1
    have hind : Measurable ind := measurable_const.indicator hs
    rw [Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (hs.preimage (by fun_prop))]
    have heq : ∀ p : (Bool × Bool) × Bool,
        ((fun p : (Bool × Bool) × Bool ↦ (p.1.1, p.1.2, p.2)) ⁻¹' s).indicator 1 p =
          ind (p.1.1, p.1.2, p.2) := fun _ ↦ rfl
    simp_rw [heq]
    rw [Measure.lintegral_compProd (f := fun p : (Bool × Bool) × Bool ↦ ind (p.1.1, p.1.2, p.2))
        (by fun_prop)]
    let κ : Kernel (Bool × Bool) Bool := Kernel.const (Bool × Bool) (Measure.dirac false)
    rw [lintegral_map
      (f := fun a : Bool × Bool ↦ ∫⁻ b : Bool, ind (a.1, a.2, b) ∂(κ a))
      (by fun_prop) measurable_projXY]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp only [κ, Kernel.const_apply, lintegral_dirac, add_apply, smul_apply,
      Measure.dirac_apply' _ hs, projXY, ind, smul_eq_mul]

/-- For `correlatedBoolModel`, `Π^*` disagrees with `Π` (in particular, `Π^*{(false, true, false)}
= 1/4` whereas `Π{(false, true, false)} = 0`), illustrating that `Γ^*` does not have the target
invariant distribution `Π`. -/
theorem correlatedBoolModel_twistedJoint_ne_joint :
    correlatedBoolModel.twistedJoint ≠ correlatedBoolModel.joint := by
  intro heq
  have h0 := congrArg (fun μ : Measure (Bool × Bool × Bool) ↦ μ {(false, true, false)}) heq
  have hRHS : correlatedBoolModel.joint {(false, true, false)} = 0 := by
    simp [correlatedBoolModel]
  have hLHS : correlatedBoolModel.twistedJoint {(false, true, false)} =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    let s : Set (Bool × Bool × Bool) := {(false, true, false)}
    have hs : MeasurableSet s := measurableSet_singleton _
    let ind : Bool × Bool × Bool → ℝ≥0∞ := s.indicator 1
    have hind : Measurable ind := measurable_const.indicator hs
    rw [ThreeBlockGibbsModel.twistedJoint,
      Measure.map_apply (by fun_prop) hs,
      ← lintegral_indicator_one (hs.preimage (by fun_prop))]
    have heq : ∀ p : (Bool × Bool) × Bool,
        ((fun p : (Bool × Bool) × Bool ↦ (p.2, p.1.1, p.1.2)) ⁻¹' s).indicator 1 p =
          ind (p.2, p.1.1, p.1.2) := fun _ ↦ rfl
    simp_rw [heq]
    rw [Measure.lintegral_compProd (f := fun p : (Bool × Bool) × Bool ↦ ind (p.2, p.1.1, p.1.2))
        (by fun_prop),
      ThreeBlockGibbsModel.marginalYZ,
      lintegral_map
        (f := fun yz : Bool × Bool ↦ ∫⁻ x : Bool, ind (x, yz.1, yz.2)
          ∂((correlatedBoolModel.condXGivenZ.comap Prod.snd measurable_snd) yz))
        (by fun_prop) measurable_projYZ]
    dsimp only [correlatedBoolModel]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    simp [Kernel.comap_apply, Kernel.const_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, projYZ, ind, s]
  rw [hLHS, hRHS] at h0
  have hne : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) ≠ 0 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact hne h0

/-- The `Z`-marginal distribution of `correlatedBoolModel` is `Measure.dirac false`. -/
theorem correlatedBoolModel_marginalZ :
    correlatedBoolModel.marginalZ = Measure.dirac false := by
  refine Measure.ext fun s hs ↦ ?_
  rw [ThreeBlockGibbsModel.marginalZ, Measure.map_apply measurable_projZ hs]
  by_cases hf : false ∈ s
  · simp only [correlatedBoolModel, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (show (false, false, false) ∈ projZ ⁻¹' s from hf),
      Measure.dirac_apply_of_mem (show (true, true, false) ∈ projZ ⁻¹' s from hf),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    simp [hf]
  · simp [correlatedBoolModel, projZ, hf]

/-- The `Z`-marginal transition kernel of `correlatedBoolModel` is constantly
`Measure.dirac false`. -/
theorem correlatedBoolModel_marginalZKernel :
    correlatedBoolModel.marginalZKernel = Kernel.const Bool (Measure.dirac false) := by
  ext z s hs
  rw [ThreeBlockGibbsModel.marginalZKernel, Kernel.comp_apply' _ _ _ hs, Kernel.const_apply]
  simp [correlatedBoolModel]

end Counterexample

end

end Papers.arxiv_2110_14611
