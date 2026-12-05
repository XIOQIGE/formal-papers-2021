module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.BoundedVariation.ThreePartDecomposition
public import PaperLib.Analysis.Sobolev.IntervalNegSobolev
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Function Spaces, Measure Topologies, and 1D `BV` Decomposition (`arXiv:2106.06470v2`)

Canonical domain `(a, b)`, normed signed measure wrappers (`FlatMeasureIoo`,
`NegSobolevMeasureIoo`), measure convergence equivalences (`measure_convergence_relations`),
and 1D Radon decomposition and Sobolev/`BV`/`SBV`/`SBV²` function space API
(`lebesgueDensityMeasure`, `bvDeriv`, `bvACDeriv`, `bvSingularPart`, `bvJumpPart`, `bvCantorPart`,
`MemW11Ioo`, `MemSBV`, `MemSBV2`, `MemLinftyLe`, `maxJump`).

## Main declarations

- `Papers.«arxiv-2106.06470».FlatMeasureIoo`, `NegSobolevMeasureIoo`,
  `measure_convergence_relations`.
- `Papers.«arxiv-2106.06470».lebesgueDensityMeasure`, `bvDeriv`, `bvACDeriv`, `bvSingularPart`,
  `bvJumpPart`, `bvCantorPart`, `MemW11Ioo`, `MemSBV`, `MemSBV2`, `MemLinftyLe`, `maxJump`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned` (lines 358–418), Section `sec_preliminaries`,
  Lemma `Lemma_weak_negativ_flat` (lines 527–618).

## Formalization notes

None.
-/

@[expose] public section
open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology Distributions

namespace Papers.arxiv_2106_06470

/-! ### 1. Canonical domain and normed measure spaces on `(a, b)` -/

/-- The open interval `(a, b) ⊂ ℝ` as an element of `Opens ℝ`. -/
def iooOpens (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
@[simp] theorem coe_iooOpens (a b : ℝ) : ((iooOpens a b : Opens ℝ) : Set ℝ) = Ioo a b := rfl
/-- The Banach space `L¹(a, b)` of real integrable equivalence classes on `(a, b)`. -/
abbrev L1Ioo (a b : ℝ) : Type := Lp ℝ 1 (volume.restrict (Ioo a b))

/-- Signed Radon measures on `(a, b)` equipped with `flatNormIoo a b`. -/
@[ext] structure FlatMeasureIoo (a b : ℝ) where
  /-- Constructor wrapping a signed Radon measure on `(a, b)`. -/
  ofSignedMeasure ::
  /-- Underlying signed Radon measure on `(a, b)`. -/
  toSignedMeasure : SignedMeasure (Ioo a b)

section FlatMeasureIoo
variable {a b : ℝ}
/-- Zero signed measure in `FlatMeasureIoo a b`. -/
instance instZeroFlat : Zero (FlatMeasureIoo a b) := ⟨⟨0⟩⟩
/-- Addition of signed measures in `FlatMeasureIoo a b`. -/
instance instAddFlat : Add (FlatMeasureIoo a b) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
/-- Negation of signed measures in `FlatMeasureIoo a b`. -/
instance instNegFlat : Neg (FlatMeasureIoo a b) := ⟨fun x ↦ ⟨-x.1⟩⟩
/-- Subtraction of signed measures in `FlatMeasureIoo a b`. -/
instance instSubFlat : Sub (FlatMeasureIoo a b) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
/-- Natural scalar multiplication on `FlatMeasureIoo a b`. -/
instance instSMulNatFlat : SMul ℕ (FlatMeasureIoo a b) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
/-- Integer scalar multiplication on `FlatMeasureIoo a b`. -/
instance instSMulIntFlat : SMul ℤ (FlatMeasureIoo a b) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
/-- Real scalar multiplication on `FlatMeasureIoo a b`. -/
noncomputable instance instSMulRealFlat : SMul ℝ (FlatMeasureIoo a b) := ⟨fun r x ↦ ⟨r • x.1⟩⟩
/-- Flat norm on `FlatMeasureIoo a b`. -/
noncomputable instance instNormFlat : Norm (FlatMeasureIoo a b) := ⟨fun x ↦ flatNormIoo a b x.1⟩
@[simp] theorem FlatMeasureIoo.toSignedMeasure_zero : (0 : FlatMeasureIoo a b).1 = 0 := rfl
@[simp] theorem FlatMeasureIoo.toSignedMeasure_add (μ ν : FlatMeasureIoo a b) :
    (μ + ν).1 = μ.1 + ν.1 := rfl
@[simp] theorem FlatMeasureIoo.toSignedMeasure_neg (μ : FlatMeasureIoo a b) : (-μ).1 = -μ.1 := rfl
@[simp] theorem FlatMeasureIoo.toSignedMeasure_sub (μ ν : FlatMeasureIoo a b) :
    (μ - ν).1 = μ.1 - ν.1 := rfl
@[simp] theorem FlatMeasureIoo.toSignedMeasure_smul (c : ℝ) (μ : FlatMeasureIoo a b) :
    (c • μ).1 = c • μ.1 := rfl
/-- Additive commutative group structure on `FlatMeasureIoo a b`. -/
instance instAddCommGroupFlat : AddCommGroup (FlatMeasureIoo a b) :=
  Function.Injective.addCommGroup FlatMeasureIoo.toSignedMeasure (fun _ _ ↦ FlatMeasureIoo.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `FlatMeasureIoo a b`. -/
noncomputable instance instModuleFlat : Module ℝ (FlatMeasureIoo a b) :=
  Function.Injective.module ℝ
    { toFun := FlatMeasureIoo.toSignedMeasure, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ FlatMeasureIoo.ext) (fun _ _ ↦ rfl)
/-- `NormedSpace.Core` witness for `FlatMeasureIoo a b`. -/
theorem FlatMeasureIoo.normedSpaceCore : NormedSpace.Core ℝ (FlatMeasureIoo a b) where
  norm_nonneg x := flatNormIoo_nonneg x.1
  norm_smul c x := by
    change flatNormIoo a b (c • x.1) = ‖c‖ * flatNormIoo a b x.1
    rw [Real.norm_eq_abs, flatNormIoo_smul]
  norm_triangle x y := flatNormIoo_add_le x.1 y.1
  norm_eq_zero_iff x := ⟨fun h ↦ FlatMeasureIoo.ext (flatNormIoo_eq_zero_iff.mp h),
    fun h ↦ by rw [h]; exact flatNormIoo_zero⟩
/-- Normed additive group structure on `FlatMeasureIoo a b` induced by `flatNormIoo a b`. -/
noncomputable instance instNormedGroupFlat : NormedAddCommGroup (FlatMeasureIoo a b) :=
  NormedAddCommGroup.ofCore FlatMeasureIoo.normedSpaceCore
@[simp] theorem FlatMeasureIoo.norm_def (μ : FlatMeasureIoo a b) :
    ‖μ‖ = flatNormIoo a b μ.toSignedMeasure := rfl
/-- Normed real vector space structure on `FlatMeasureIoo a b`. -/
noncomputable instance instNormedSpaceFlat : NormedSpace ℝ (FlatMeasureIoo a b) :=
  NormedSpace.ofCore FlatMeasureIoo.normedSpaceCore
/-- Linear equivalence between `FlatMeasureIoo a b` and `SignedMeasure (Ioo a b)`. -/
noncomputable def FlatMeasureIoo.equivSignedMeasure (a b : ℝ) :
    FlatMeasureIoo a b ≃ₗ[ℝ] SignedMeasure (Ioo a b) :=
  { toFun := FlatMeasureIoo.toSignedMeasure, invFun := FlatMeasureIoo.ofSignedMeasure
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem tendsto_flatMeasureIoo_iff {ι : Type*} {l : Filter ι}
    {m : ι → SignedMeasure (Ioo a b)} {m₀ : SignedMeasure (Ioo a b)} :
    Tendsto (fun i ↦ FlatMeasureIoo.ofSignedMeasure (m i)) l
      (𝓝 (FlatMeasureIoo.ofSignedMeasure m₀)) ↔
        Tendsto (fun i ↦ flatNormIoo a b (m i - m₀)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; rfl
end FlatMeasureIoo

/-- Signed Radon measures on `(a, b)` (`a < b`) equipped with `negSobolevNormIoo hab q'`. -/
@[ext] structure NegSobolevMeasureIoo {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞)
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] where
  /-- Constructor wrapping a signed Radon measure on `(a, b)`. -/
  ofSignedMeasure ::
  /-- Underlying signed Radon measure on `(a, b)`. -/
  toSignedMeasure : SignedMeasure (Ioo a b)

section NegSobolevMeasureIoo
variable {a b : ℝ} (hab : a < b) (q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)]
/-- Zero signed measure in `NegSobolevMeasureIoo hab q'`. -/
instance instZeroNegSob : Zero (NegSobolevMeasureIoo hab q') := ⟨⟨0⟩⟩
/-- Addition of signed measures in `NegSobolevMeasureIoo hab q'`. -/
instance instAddNegSob : Add (NegSobolevMeasureIoo hab q') := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
/-- Negation of signed measures in `NegSobolevMeasureIoo hab q'`. -/
instance instNegNegSob : Neg (NegSobolevMeasureIoo hab q') := ⟨fun x ↦ ⟨-x.1⟩⟩
/-- Subtraction of signed measures in `NegSobolevMeasureIoo hab q'`. -/
instance instSubNegSob : Sub (NegSobolevMeasureIoo hab q') := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
/-- Natural scalar multiplication on `NegSobolevMeasureIoo hab q'`. -/
instance instSMulNatNegSob : SMul ℕ (NegSobolevMeasureIoo hab q') := ⟨fun n x ↦ ⟨n • x.1⟩⟩
/-- Integer scalar multiplication on `NegSobolevMeasureIoo hab q'`. -/
instance instSMulIntNegSob : SMul ℤ (NegSobolevMeasureIoo hab q') := ⟨fun n x ↦ ⟨n • x.1⟩⟩
/-- Real scalar multiplication on `NegSobolevMeasureIoo hab q'`. -/
noncomputable instance instSMulRealNegSob : SMul ℝ (NegSobolevMeasureIoo hab q') :=
  ⟨fun r x ↦ ⟨r • x.1⟩⟩
/-- Negative Sobolev norm on `NegSobolevMeasureIoo hab q'`. -/
noncomputable instance instNormNegSob : Norm (NegSobolevMeasureIoo hab q') :=
  ⟨fun x ↦ negSobolevNormIoo hab q' x.1⟩
@[simp] theorem NegSobolevMeasureIoo.toSignedMeasure_zero :
    (0 : NegSobolevMeasureIoo hab q').1 = 0 := rfl
@[simp] theorem NegSobolevMeasureIoo.toSignedMeasure_add (μ ν : NegSobolevMeasureIoo hab q') :
    (μ + ν).1 = μ.1 + ν.1 := rfl
@[simp] theorem NegSobolevMeasureIoo.toSignedMeasure_neg (μ : NegSobolevMeasureIoo hab q') :
    (-μ).1 = -μ.1 := rfl
@[simp] theorem NegSobolevMeasureIoo.toSignedMeasure_sub (μ ν : NegSobolevMeasureIoo hab q') :
    (μ - ν).1 = μ.1 - ν.1 := rfl
@[simp] theorem NegSobolevMeasureIoo.toSignedMeasure_smul (c : ℝ)
    (μ : NegSobolevMeasureIoo hab q') : (c • μ).1 = c • μ.1 := rfl
/-- Additive commutative group structure on `NegSobolevMeasureIoo hab q'`. -/
instance instAddCommGroupNegSob : AddCommGroup (NegSobolevMeasureIoo hab q') :=
  Function.Injective.addCommGroup NegSobolevMeasureIoo.toSignedMeasure
    (fun _ _ ↦ NegSobolevMeasureIoo.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `NegSobolevMeasureIoo hab q'`. -/
noncomputable instance instModuleNegSob : Module ℝ (NegSobolevMeasureIoo hab q') :=
  Function.Injective.module ℝ
    { toFun := NegSobolevMeasureIoo.toSignedMeasure, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ NegSobolevMeasureIoo.ext) (fun _ _ ↦ rfl)
/-- `NormedSpace.Core` witness for `NegSobolevMeasureIoo hab q'`. -/
theorem NegSobolevMeasureIoo.normedSpaceCore :
    NormedSpace.Core ℝ (NegSobolevMeasureIoo hab q') where
  norm_nonneg x := negSobolevNormIoo_nonneg hab q' x.1
  norm_smul c x := by
    change negSobolevNormIoo hab q' (c • x.1) = ‖c‖ * negSobolevNormIoo hab q' x.1
    rw [Real.norm_eq_abs, negSobolevNormIoo_smul]
  norm_triangle x y := negSobolevNormIoo_add_le hab q' x.1 y.1
  norm_eq_zero_iff x := ⟨fun h ↦ NegSobolevMeasureIoo.ext
      ((negSobolevNormIoo_eq_zero_iff hab (Fact.out : q' < ⊤).ne).mp h),
    fun h ↦ by rw [h]; exact negSobolevNormIoo_zero hab q'⟩
/-- Normed additive group structure on `NegSobolevMeasureIoo hab q'`. -/
noncomputable instance instNormedGroupNegSob : NormedAddCommGroup (NegSobolevMeasureIoo hab q') :=
  NormedAddCommGroup.ofCore (NegSobolevMeasureIoo.normedSpaceCore hab q')
@[simp] theorem NegSobolevMeasureIoo.norm_def (μ : NegSobolevMeasureIoo hab q') :
    ‖μ‖ = negSobolevNormIoo hab q' μ.toSignedMeasure := rfl
/-- Normed real vector space structure on `NegSobolevMeasureIoo hab q'`. -/
noncomputable instance instNormedSpaceNegSob : NormedSpace ℝ (NegSobolevMeasureIoo hab q') :=
  NormedSpace.ofCore (NegSobolevMeasureIoo.normedSpaceCore hab q')
/-- Linear equivalence between `NegSobolevMeasureIoo hab q'` and `SignedMeasure (Ioo a b)`. -/
noncomputable def NegSobolevMeasureIoo.equivSignedMeasure :
    NegSobolevMeasureIoo hab q' ≃ₗ[ℝ] SignedMeasure (Ioo a b) :=
  { toFun := NegSobolevMeasureIoo.toSignedMeasure, invFun := NegSobolevMeasureIoo.ofSignedMeasure
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end NegSobolevMeasureIoo

@[simp] theorem tendsto_negSobolevMeasureIoo_iff {a b : ℝ} {hab : a < b} {q' : ℝ≥0∞}
    [Fact (1 ≤ q')] [Fact (q' < ⊤)] {ι : Type*} {l : Filter ι}
    {m : ι → SignedMeasure (Ioo a b)} {m₀ : SignedMeasure (Ioo a b)} :
    Tendsto (fun i ↦ (NegSobolevMeasureIoo.ofSignedMeasure (m i) :
      NegSobolevMeasureIoo hab q')) l (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure m₀)) ↔
        Tendsto (fun i ↦ negSobolevNormIoo hab q' (m i - m₀)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; rfl

/-- Convergence relations between `W^{-1,q}(a, b)`, weak-*, and flat norm (`main.tex:610–618`). -/
theorem measure_convergence_relations {a b : ℝ} (hab : a < b)
    (μ : ℕ → SignedMeasure (Ioo a b)) (ν : SignedMeasure (Ioo a b)) :
    (∀ (q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)],
      Tendsto (fun n ↦ (NegSobolevMeasureIoo.ofSignedMeasure (μ n) :
        NegSobolevMeasureIoo hab q')) atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure ν)) →
          Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (μ n)) atTop
            (𝓝 (FlatMeasureIoo.ofSignedMeasure ν))) ∧
    (TendstoWeakStarIoo a b μ ν → Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (μ n)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure ν))) ∧
    (Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (μ n)) atTop
      (𝓝 (FlatMeasureIoo.ofSignedMeasure ν)) → (∃ M : ℝ, ∀ n, (μ n).radonNorm ≤ M) →
        TendstoWeakStarIoo a b μ ν) :=
  ⟨fun q' _ _ h ↦ tendsto_flatMeasureIoo_iff.mpr (tendsto_flatNormIoo_of_tendsto_negSobolevNormIoo
      hab (Fact.out : q' < ⊤).ne (tendsto_negSobolevMeasureIoo_iff.mp h)),
    fun h ↦ tendsto_flatMeasureIoo_iff.mpr (tendsto_flatNormIoo_of_tendstoWeakStarIoo hab h),
    fun hf hb ↦ tendstoWeakStarIoo_of_tendsto_flatNormIoo (tendsto_flatMeasureIoo_iff.mp hf) hb⟩

/-! ### 2. 1D `BV`, `W^{1,1}`, `SBV`, `SBV²`, and signed Radon decomposition on `(a, b)` -/

/-- The signed Radon measure `g ℒ¹` on `(a, b)` with Lebesgue density `g`. -/
noncomputable def lebesgueDensityMeasure (a b : ℝ) (g : ℝ → ℝ) :
    SignedMeasure (Ioo a b) := (lebesgueIoo a b).withDensityᵥ (fun x : Ioo a b ↦ g x.1)
/-- The Radon–Nikodým density of `γ : SignedMeasure (Ioo a b)` with respect to `ℒ¹` on `(a, b)`,
extended by `0` outside `(a, b)`. -/
noncomputable def measureACDensity (a b : ℝ) (γ : SignedMeasure (Ioo a b)) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo a b then γ.rnDeriv (lebesgueIoo a b) ⟨x, hx⟩ else 0
/-- The distributional derivative measure `Du ∈ 𝓜(a, b)` of `u` on `(a, b)`. -/
noncomputable def bvDeriv (a b : ℝ) (u : ℝ → ℝ) : SignedMeasure (Ioo a b) :=
  derivSignedMeasure a b u
/-- The approximate derivative `u'` (Lebesgue density of `Du`) on `(a, b)`. -/
noncomputable def bvACDeriv (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  measureACDensity a b (bvDeriv a b u) x
/-- The singular part `D^s u` of `Du` with respect to Lebesgue measure on `(a, b)`. -/
noncomputable def bvSingularPart (a b : ℝ) (u : ℝ → ℝ) : SignedMeasure (Ioo a b) :=
  (derivSignedMeasure a b u).singularPart (lebesgueIoo a b)
/-- The atomic jump part `D^j u` of `Du` on `(a, b)`. -/
noncomputable def bvJumpPart (a b : ℝ) (u : ℝ → ℝ) : SignedMeasure (Ioo a b) :=
  (derivSignedMeasure a b u).atomicPart
/-- The diffuse Cantor part `D^c u` of `Du` on `(a, b)`. -/
noncomputable def bvCantorPart (a b : ℝ) (u : ℝ → ℝ) : SignedMeasure (Ioo a b) :=
  (derivSignedMeasure a b u).singularContinuousPart (lebesgueIoo a b)
/-- Supremum `sup_{x ∈ J_u} |[u](x)|` of jump amplitudes on `(a, b)` (`0` when `J_u = ∅`). -/
noncomputable def maxJump (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |approxJump u x|) '' approxJumpSet a b u)
/-- Essential bound `‖u‖_{L^∞(a, b)} ≤ K` (`|u(x)| ≤ K` for a.e. `x ∈ (a, b)`). -/
def MemLinftyLe (a b K : ℝ) (u : ℝ → ℝ) : Prop := ∀ᵐ x ∂volume.restrict (Ioo a b), |u x| ≤ K
/-- Membership of `u` in `W^{1,1}(a, b)` via `TauCeti.W1p`. -/
def MemW11Ioo (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ U : W1p volume (iooOpens a b) 1, (W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u
/-- Membership of `u` in `SBV(a, b)`: `u ∈ BV(a, b)` with `D^c u = 0`. -/
def MemSBV (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  MemBV volume (iooOpens a b) u ∧ bvCantorPart a b u = 0
/-- Membership of `u` in `SBV²(a, b)`: `u ∈ SBV(a, b)` with `u' ∈ L²(a, b)` and `#J_u < ∞`. -/
def MemSBV2 (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  MemSBV a b u ∧ MemLp (bvACDeriv a b u) 2 (volume.restrict (Ioo a b)) ∧
    (approxJumpSet a b u).Finite

/-- Unfolding identity for `lebesgueDensityMeasure`. -/
theorem lebesgueDensityMeasure_def (a b : ℝ) (g : ℝ → ℝ) :
    lebesgueDensityMeasure a b g = (lebesgueIoo a b).withDensityᵥ (fun x : Ioo a b ↦ g x.1) := rfl
/-- Evaluation identity for `measureACDensity`. -/
theorem measureACDensity_apply (a b : ℝ) (γ : SignedMeasure (Ioo a b)) (x : ℝ) :
    measureACDensity a b γ x = if hx : x ∈ Ioo a b then γ.rnDeriv (lebesgueIoo a b) ⟨x, hx⟩
      else 0 := rfl
/-- Unfolding identity for `bvDeriv`. -/
theorem bvDeriv_def (a b : ℝ) (u : ℝ → ℝ) : bvDeriv a b u = derivSignedMeasure a b u := rfl
/-- Evaluation identity for `bvACDeriv`. -/
theorem bvACDeriv_apply (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    bvACDeriv a b u x = measureACDensity a b (bvDeriv a b u) x := rfl
/-- Unfolding identity for `bvSingularPart`. -/
theorem bvSingularPart_def (a b : ℝ) (u : ℝ → ℝ) :
    bvSingularPart a b u = (derivSignedMeasure a b u).singularPart (lebesgueIoo a b) := rfl
/-- Unfolding identity for `bvJumpPart`. -/
theorem bvJumpPart_def (a b : ℝ) (u : ℝ → ℝ) :
    bvJumpPart a b u = (derivSignedMeasure a b u).atomicPart := rfl
/-- Unfolding identity for `bvCantorPart`. -/
theorem bvCantorPart_def (a b : ℝ) (u : ℝ → ℝ) :
    bvCantorPart a b u = (derivSignedMeasure a b u).singularContinuousPart (lebesgueIoo a b) := rfl
/-- Unfolding identity for `maxJump`. -/
theorem maxJump_def (a b : ℝ) (u : ℝ → ℝ) :
    maxJump a b u = sSup ((fun x ↦ |approxJump u x|) '' approxJumpSet a b u) := rfl
/-- Defining equivalence for `MemW11Ioo`. -/
theorem memW11Ioo_iff (a b : ℝ) (u : ℝ → ℝ) :
    MemW11Ioo a b u ↔
      ∃ U : W1p volume (iooOpens a b) 1, (W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u :=
  Iff.rfl

section BVSpaceAPI
variable {a b K : ℝ}
/-- Congruence of `lebesgueDensityMeasure` under a.e. equality on `(a, b)`. -/
theorem lebesgueDensityMeasure_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume.restrict (Ioo a b)] g₂) :
    lebesgueDensityMeasure a b g₁ = lebesgueDensityMeasure a b g₂ :=
  WithDensityᵥEq.congr_ae (ae_lebesgueIoo_iff.mpr h)
/-- Linearity of `lebesgueDensityMeasure` under subtraction of integrable densities. -/
theorem lebesgueDensityMeasure_sub {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Ioo a b) volume) (hg₂ : IntegrableOn g₂ (Ioo a b) volume) :
    lebesgueDensityMeasure a b (fun x ↦ g₁ x - g₂ x) =
      lebesgueDensityMeasure a b g₁ - lebesgueDensityMeasure a b g₂ :=
  withDensityᵥ_sub ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hg₁)
    ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hg₂)
/-- Linearity of `lebesgueDensityMeasure` under addition of integrable densities. -/
theorem lebesgueDensityMeasure_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Ioo a b) volume) (hg₂ : IntegrableOn g₂ (Ioo a b) volume) :
    lebesgueDensityMeasure a b (fun x ↦ g₁ x + g₂ x) =
      lebesgueDensityMeasure a b g₁ + lebesgueDensityMeasure a b g₂ :=
  withDensityᵥ_add ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hg₁)
    ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hg₂)
/-- Total variation norm of `g ℒ¹` equals `∫_a^b |g|`. -/
theorem radonNorm_lebesgueDensityMeasure {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
    (lebesgueDensityMeasure a b g).radonNorm = ∫ x in Ioo a b, |g x| := by
  rw [lebesgueDensityMeasure, ← measureIota_def,
    radonNorm_measureIota_eq_integral_abs ((integrable_lebesgueIoo_iff_integrableOn a b g).mpr hg),
    integral_lebesgueIoo_eq_setIntegral a b (fun x ↦ |g x|)]
/-- Equality `g₁ ℒ¹ = g₂ ℒ¹` of integrable densities implies `g₁ =ᵐ g₂` on `(a, b)`. -/
theorem ae_eq_of_lebesgueDensityMeasure_eq {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Ioo a b) volume) (hg₂ : IntegrableOn g₂ (Ioo a b) volume)
    (heq : lebesgueDensityMeasure a b g₁ = lebesgueDensityMeasure a b g₂) :
    g₁ =ᵐ[volume.restrict (Ioo a b)] g₂ := by
  have h₁ := SignedMeasure.measurePiFn_measureIota_ae_eq
    ((integrable_lebesgueIoo_iff_integrableOn a b g₁).mpr hg₁)
  have h₂ := SignedMeasure.measurePiFn_measureIota_ae_eq
    ((integrable_lebesgueIoo_iff_integrableOn a b g₂).mpr hg₂)
  rw [measureIota_def] at h₁ h₂
  dsimp only [lebesgueDensityMeasure] at heq
  rw [heq] at h₁
  exact ae_lebesgueIoo_iff.mp (h₁.symm.trans h₂)
/-- Integrability of `measureACDensity a b γ` on `(a, b)`. -/
theorem integrableOn_measureACDensity (a b : ℝ) (γ : SignedMeasure (Ioo a b)) :
    IntegrableOn (measureACDensity a b γ) (Ioo a b) volume :=
  (integrable_lebesgueIoo_iff_integrableOn a b _).mp <|
    (funext fun x ↦ dite_eq_left x.2 : (fun x : Ioo a b ↦ measureACDensity a b γ x.1) = _) ▸
      SignedMeasure.integrable_rnDeriv γ (lebesgueIoo a b)

/-- Lebesgue decomposition and variation properties of `σ + g ℒ¹` for `σ ⟂ᵥ ℒ¹`. -/
theorem singular_add_lebesgueDensityMeasure_props {σ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hσ : σ ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure) (hg : IntegrableOn g (Ioo a b) volume) :
    (σ + lebesgueDensityMeasure a b g).singularPart (lebesgueIoo a b) = σ ∧
      measureACDensity a b (σ + lebesgueDensityMeasure a b g) =ᵐ[volume.restrict (Ioo a b)] g ∧
      (σ + lebesgueDensityMeasure a b g).totalVariation =
        σ.totalVariation + (lebesgueDensityMeasure a b g).totalVariation ∧
      (σ + lebesgueDensityMeasure a b g).radonNorm = σ.radonNorm + ∫ x in Ioo a b, |g x| := by
  have hrn := SignedMeasure.eq_rnDeriv σ (fun x : Ioo a b ↦ g x.1)
    ((integrable_lebesgueIoo_iff_integrableOn a b g).mpr hg) hσ rfl
  have hac_ms : σ ⟂ᵥ lebesgueDensityMeasure a b g := by
    have h0 := Measure.withDensityᵥ_absolutelyContinuous (lebesgueIoo a b) fun x : Ioo a b ↦ g x.1
    rw [SignedMeasure.mutuallySingular_iff]
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hσ
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h0
    exact hσ.mono_ac Measure.AbsolutelyContinuous.rfl h0
  refine ⟨(SignedMeasure.eq_singularPart σ (fun x : Ioo a b ↦ g x.1) hσ rfl).symm,
    ae_lebesgueIoo_iff.mp (hrn.mono fun x hx ↦ ?_),
    SignedMeasure.totalVariation_add_of_mutuallySingular hac_ms, ?_⟩
  · rw [measureACDensity, dite_eq_left x.2, lebesgueDensityMeasure, ← hx]
  · rw [SignedMeasure.radonNorm_add_of_mutuallySingular hac_ms, radonNorm_lebesgueDensityMeasure hg]

/-- The AC density of `g ℒ¹` recovers `g` a.e. on `(a, b)`. -/
theorem measureACDensity_lebesgueDensityMeasure_ae {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    measureACDensity a b (lebesgueDensityMeasure a b g) =ᵐ[volume.restrict (Ioo a b)] g := by
  simpa using (singular_add_lebesgueDensityMeasure_props
    VectorMeasure.MutuallySingular.zero_left hg).2.1
/-- Congruence of `bvDeriv` under a.e. equality on `(a, b)`. -/
theorem bvDeriv_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    bvDeriv a b u₁ = bvDeriv a b u₂ := derivSignedMeasure_congr_ae h
/-- Congruence of `bvACDeriv` under a.e. equality on `(a, b)`. -/
theorem bvACDeriv_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    bvACDeriv a b u₁ = bvACDeriv a b u₂ := funext fun x ↦ by
  rw [bvACDeriv, bvACDeriv, bvDeriv_congr_ae h]
/-- Congruence of `bvSingularPart` under a.e. equality on `(a, b)`. -/
theorem bvSingularPart_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    bvSingularPart a b u₁ = bvSingularPart a b u₂ := by
  rw [bvSingularPart, bvSingularPart, derivSignedMeasure_congr_ae h]
/-- Congruence of `bvJumpPart` under a.e. equality on `(a, b)`. -/
theorem bvJumpPart_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    bvJumpPart a b u₁ = bvJumpPart a b u₂ := by
  rw [bvJumpPart, bvJumpPart, derivSignedMeasure_congr_ae h]
/-- Congruence of `bvCantorPart` under a.e. equality on `(a, b)`. -/
theorem bvCantorPart_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    bvCantorPart a b u₁ = bvCantorPart a b u₂ := by
  rw [bvCantorPart, bvCantorPart, derivSignedMeasure_congr_ae h]
/-- Congruence of `approxJump` at `x ∈ (a, b)` for a.e.-equal `BV(a, b)` functions. -/
theorem approxJump_congr_ae_of_memBV {x : ℝ} {u₁ u₂ : ℝ → ℝ} (hu₁ : MemBV volume (iooOpens a b) u₁)
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) (hx : x ∈ Ioo a b) :
    approxJump u₁ x = approxJump u₂ x := by
  have hab : a < b := hx.1.trans hx.2
  rw [← derivSignedMeasure_singleton_eq_approxJump_of_memBV hab hu₁ ⟨x, hx⟩,
    ← derivSignedMeasure_singleton_eq_approxJump_of_memBV hab ((memBV_congr_ae h).mp hu₁) ⟨x, hx⟩,
    derivSignedMeasure_congr_ae h]
/-- Congruence of `approxJumpSet` for a.e.-equal `BV(a, b)` functions. -/
theorem approxJumpSet_congr_ae_of_memBV {u₁ u₂ : ℝ → ℝ} (hu₁ : MemBV volume (iooOpens a b) u₁)
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) : approxJumpSet a b u₁ = approxJumpSet a b u₂ := by
  ext x; simp only [mem_approxJumpSet_iff]
  exact and_congr_right fun hx ↦ by rw [approxJump_congr_ae_of_memBV hu₁ h hx]
/-- Nonnegativity of `maxJump a b u`. -/
theorem maxJump_nonneg (a b : ℝ) (u : ℝ → ℝ) : 0 ≤ maxJump a b u :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
/-- Pointwise jump bound `|approxJump u x| ≤ maxJump a b u` for `u ∈ BV(a, b)` and `x ∈ J_u`. -/
theorem abs_approxJump_le_maxJump {x : ℝ} {u : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u)
    (hx : x ∈ approxJumpSet a b u) : |approxJump u x| ≤ maxJump a b u := by
  have hab : a < b := hx.1.1.trans hx.1.2
  obtain ⟨-, hsum, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  refine le_csSup ⟨∑' y : approxJumpSet a b u, |approxJump u y.1|, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hsum.le_tsum (⟨y, hy⟩ : approxJumpSet a b u) fun _ _ ↦ abs_nonneg _
/-- Congruence of `maxJump` for a.e.-equal `BV(a, b)` functions. -/
theorem maxJump_congr_ae_of_memBV {u₁ u₂ : ℝ → ℝ} (hu₁ : MemBV volume (iooOpens a b) u₁)
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) : maxJump a b u₁ = maxJump a b u₂ := by
  have hset : ((fun x ↦ |approxJump u₁ x|) '' approxJumpSet a b u₁) =
      ((fun x ↦ |approxJump u₂ x|) '' approxJumpSet a b u₂) := by
    rw [← approxJumpSet_congr_ae_of_memBV hu₁ h]
    exact image_congr fun x hx ↦ congrArg abs (approxJump_congr_ae_of_memBV hu₁ h hx.1)
  rw [maxJump, maxJump, hset]
/-- Integrability of `bvACDeriv a b u` on `(a, b)`. -/
theorem integrableOn_bvACDeriv (a b : ℝ) (u : ℝ → ℝ) :
    IntegrableOn (bvACDeriv a b u) (Ioo a b) volume :=
  integrableOn_measureACDensity a b (bvDeriv a b u)
/-- Radon–Nikodým decomposition `Du = u' ℒ¹ + D^s u` on `(a, b)`. -/
theorem bvDeriv_eq_add_singularPart (u : ℝ → ℝ) :
    bvDeriv a b u = lebesgueDensityMeasure a b (bvACDeriv a b u) + bvSingularPart a b u := by
  have hac : lebesgueDensityMeasure a b (bvACDeriv a b u) =
      (derivSignedMeasure a b u).acPart (lebesgueIoo a b) :=
    WithDensityᵥEq.congr_ae (Filter.Eventually.of_forall fun x ↦ dite_eq_left x.2)
  rw [bvDeriv, bvSingularPart, hac, SignedMeasure.acPart_add_singularPart]
/-- Decomposition `D^s u = D^j u + D^c u` into atomic jump part and diffuse Cantor part. -/
theorem bvSingularPart_eq_jump_add_cantor (u : ℝ → ℝ) :
    bvSingularPart a b u = bvJumpPart a b u + bvCantorPart a b u := by
  rw [bvSingularPart, bvJumpPart, bvCantorPart, SignedMeasure.singularContinuousPart_def,
    ← SignedMeasure.atomicPart_singularPart_eq (derivSignedMeasure a b u) (lebesgueIoo a b),
    SignedMeasure.atomicPart_add_diffusePart]
/-- Orthogonal Radon decomposition properties of `D^s u + g ℒ¹` on `(a, b)`. -/
theorem bvSingularPart_add_lebesgueDensityMeasure_props (u : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    (bvSingularPart a b u + lebesgueDensityMeasure a b g).singularPart (lebesgueIoo a b) =
        bvSingularPart a b u ∧
      measureACDensity a b (bvSingularPart a b u + lebesgueDensityMeasure a b g)
        =ᵐ[volume.restrict (Ioo a b)] g ∧
      (bvSingularPart a b u + lebesgueDensityMeasure a b g).totalVariation =
        (bvSingularPart a b u).totalVariation + (lebesgueDensityMeasure a b g).totalVariation ∧
      (bvSingularPart a b u + lebesgueDensityMeasure a b g).radonNorm =
        (bvSingularPart a b u).radonNorm + ∫ x in Ioo a b, |g x| :=
  singular_add_lebesgueDensityMeasure_props (SignedMeasure.mutuallySingular_singularPart _ _) hg
/-- Uniqueness of the integrable density `g` in `D^s u + g ℒ¹`. -/
theorem ae_eq_of_bvSingularPart_add_lebesgueDensityMeasure_eq {u g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Ioo a b) volume) (hg₂ : IntegrableOn g₂ (Ioo a b) volume)
    (heq : bvSingularPart a b u + lebesgueDensityMeasure a b g₁ =
      bvSingularPart a b u + lebesgueDensityMeasure a b g₂) :
    g₁ =ᵐ[volume.restrict (Ioo a b)] g₂ :=
  ae_eq_of_lebesgueDensityMeasure_eq hg₁ hg₂ (add_left_cancel heq)

@[simp, grind =] theorem memLinftyLe_iff (u : ℝ → ℝ) :
    MemLinftyLe a b K u ↔ ∀ᵐ x ∂volume.restrict (Ioo a b), |u x| ≤ K := Iff.rfl
/-- Congruence of `MemLinftyLe` under a.e. equality on `(a, b)`. -/
theorem MemLinftyLe.congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂)
    (hu₁ : MemLinftyLe a b K u₁) : MemLinftyLe a b K u₂ := by
  filter_upwards [hu₁, h] with _ hx hxy; rwa [← hxy]
/-- Equivalence between `MemLinftyLe a b K u` and `eLpNorm u ⊤ ≤ K` when `0 ≤ K`. -/
theorem memLinftyLe_iff_eLpNorm_top_le (hK : 0 ≤ K) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    MemLinftyLe a b K u ↔ eLpNorm u ⊤ (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal K := by
  rw [MemLinftyLe, eLpNorm_exponent_top hu, eLpNormEssSup_eq_essSup_eNorm]
  refine ⟨fun h ↦ essSup_le_of_ae_le _ (h.mono fun _ hx ↦ ?_), fun h ↦ ?_⟩
  · dsimp only; rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hK]
  · filter_upwards [ENNReal.ae_le_essSup fun x ↦ ‖u x‖ₑ] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp
      (by simpa [Real.eNorm_eq_ofReal_abs] using hx.trans h)

/-- Congruence of `MemW11Ioo` under a.e. equality on `(a, b)`. -/
theorem MemW11Ioo.congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    MemW11Ioo a b u₁ → MemW11Ioo a b u₂ := fun ⟨U, hU⟩ ↦ ⟨U, hU.trans h⟩
private lemma w1p_intervalRep_props (hab : a < b) (U : W1p volume (iooOpens a b) 1) :
    let v : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab U (projIcc a b hab.le t)
    AbsolutelyContinuousOnInterval v a b ∧
      (W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv v ∧
      v =ᵐ[volume.restrict (Ioo a b)] (W1p.value U : ℝ → ℝ) := by
  refine ⟨W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab U, ?_,
    (W1p.value_ae_eq_intervalRepresentativeL hab U).symm⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab U] with t ht hmem
  exact (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hmem)).deriv.symm
/-- Characterization of `MemW11Ioo a b u` via an `AbsolutelyContinuousOnInterval` representative. -/
theorem memW11Ioo_iff_exists_absolutelyContinuous (hab : a < b) {u : ℝ → ℝ} :
    MemW11Ioo a b u ↔ ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v a b ∧
      IntegrableOn (deriv v) (Ioo a b) volume ∧ v =ᵐ[volume.restrict (Ioo a b)] u := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨v, hv_ac, hv_int, hv_ae⟩ ↦ ?_⟩
  · obtain ⟨hv_ac, hgrad_ae, hv_val⟩ := w1p_intervalRep_props hab U
    exact ⟨_, hv_ac, (L1.integrable_coeFn (W1p.gradient U)).congr hgrad_ae, hv_val.trans hU⟩
  · obtain ⟨U, hU_val, -⟩ :=
      hv_ac.exists_w1p_value_gradient_ae_eq (p := 1) (memLp_one_iff_integrable.mpr hv_int)
    exact ⟨U, hU_val.trans hv_ae⟩

/-- Distributional derivative of an `AbsolutelyContinuousOnInterval` function equals `v' ℒ¹`. -/
theorem bvDeriv_of_absolutelyContinuousOnInterval (hab : a < b) {v : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v a b) :
    MemBV volume (iooOpens a b) v ∧ IntegrableOn (deriv v) (Ioo a b) volume ∧
      bvDeriv a b v = lebesgueDensityMeasure a b (deriv v) := by
  have hv_ext_bv : BoundedVariationOn (IccExtend hab.le fun x : Icc a b ↦ v x.1) univ :=
    BoundedVariationOn.IccExtend (by simpa [uIcc_of_le hab.le] using hv.boundedVariationOn) hab.le
  have hv_ae_ext : IccExtend hab.le (fun x : Icc a b ↦ v x.1) =ᵐ[volume.restrict (Ioo a b)] v :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦
      IccExtend_of_mem hab.le (fun y : Icc a b ↦ v y.1) (Ioo_subset_Icc_self hx)
  have hv_memBV : MemBV volume (iooOpens a b) v :=
    (memBV_congr_ae hv_ae_ext).mp <| memBV_iff.mpr
      ⟨((hv_ext_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
        isCompact_Icc).mono_set Ioo_subset_Icc_self, hv_ext_bv.totalVariationOn_lt_top _⟩
  have hderiv_int : IntegrableOn (deriv v) (Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hv.intervalIntegrable_deriv).mono_set
      Ioo_subset_Ioc_self
  refine ⟨hv_memBV, hderiv_int, signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_⟩
  have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hv_memBV ψ
  obtain ⟨L, hL⟩ := (ψ.contDiff.of_le (by simp)).lipschitzWith_of_hasCompactSupport
    ψ.hasCompactSupport one_ne_zero
  have hibp := hv.integral_mul_deriv_eq_deriv_mul hL.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).1.ne rfl,
    image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).2.ne rfl,
    mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hlhs : ∫ x in a..b, v x * deriv ψ x = ∫ x, deriv ψ x * v x := by
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ψ.tsupport_subset (tsupport_deriv_subset hm)), mul_zero]]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hrhs : ∫ x in a..b, deriv v x * ψ x =
      ∫ᵛ x : Ioo a b, ψ x.1 ∂[mul ℝ ℝ; lebesgueDensityMeasure a b (deriv v)] := by
    have hψ_meas : AEStronglyMeasurable (fun x : Ioo a b ↦ ψ x.1) (lebesgueIoo a b) :=
      (ψ.continuous.comp continuous_subtype_val).aestronglyMeasurable
    rw [lebesgueDensityMeasure, VectorMeasure.integral_withDensityᵥ (mul ℝ ℝ)
      ((integrable_lebesgueIoo_iff_integrableOn a b (deriv v)).mpr hderiv_int)
      (VectorMeasure.integrable_withDensityᵥ_of_bound hψ_meas Cψ (ae_of_all _ fun x ↦ hCψ x.1))]
    simp only [mul_apply']
    rw [integral_lebesgueIoo_eq_setIntegral a b (fun x ↦ ψ x * deriv v x),
      intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
  rw [bvDeriv]; linarith

/-- Every `W^{1,1}(a, b)` function belongs to `BV(a, b)`. -/
theorem MemW11Ioo.memBV {u : ℝ → ℝ} (hu : MemW11Ioo a b u) : MemBV volume (iooOpens a b) u := by
  rcases le_or_gt b a with hba | hab
  · exact (memBV_congr_ae (by simp [Ioo_eq_empty_of_le hba, Filter.EventuallyEq])).mp MemBV.zero
  · obtain ⟨v, hv_ac, -, hv_ae⟩ := (memW11Ioo_iff_exists_absolutelyContinuous hab).mp hu
    exact (memBV_congr_ae hv_ae).mp (bvDeriv_of_absolutelyContinuousOnInterval hab hv_ac).1
/-- Every `W^{1,1}(a, b)` function has vanishing singular derivative `D^s u = 0`. -/
theorem MemW11Ioo.bvSingularPart_eq_zero {u : ℝ → ℝ} (hu : MemW11Ioo a b u) :
    bvSingularPart a b u = 0 := by
  rcases le_or_gt b a with hba | hab
  · have : IsEmpty (Ioo a b) := by rw [Ioo_eq_empty_of_le hba]; infer_instance
    ext s _; rw [Subsingleton.elim s ∅, VectorMeasure.empty, zero_apply]
  · obtain ⟨v, hv_ac, hv_int, hv_ae⟩ := (memW11Ioo_iff_exists_absolutelyContinuous hab).mp hu
    rw [← bvSingularPart_congr_ae hv_ae, bvSingularPart, ← bvDeriv,
      (bvDeriv_of_absolutelyContinuousOnInterval hab hv_ac).2.2]
    simpa using (singular_add_lebesgueDensityMeasure_props
      VectorMeasure.MutuallySingular.zero_left hv_int).1
/-- Classical a.e. derivative of an AC representative agrees a.e. with `bvACDeriv`. -/
theorem MemW11Ioo.deriv_ae_eq_bvACDeriv (hab : a < b) {u v : ℝ → ℝ}
    (hv_ac : AbsolutelyContinuousOnInterval v a b) (hv_ae : v =ᵐ[volume.restrict (Ioo a b)] u) :
    deriv v =ᵐ[volume.restrict (Ioo a b)] bvACDeriv a b u := by
  obtain ⟨-, hv_int, hdsm⟩ := bvDeriv_of_absolutelyContinuousOnInterval hab hv_ac
  rw [← bvACDeriv_congr_ae hv_ae]
  change deriv v =ᵐ[volume.restrict (Ioo a b)] measureACDensity a b (bvDeriv a b v)
  rw [hdsm]; exact (measureACDensity_lebesgueDensityMeasure_ae hv_int).symm
/-- Weak `W^{1,1}` gradient agrees a.e. with `bvACDeriv`. -/
theorem MemW11Ioo.gradient_ae_eq_bvACDeriv {u : ℝ → ℝ} (U : W1p volume (iooOpens a b) 1)
    (hU : (W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u) :
    (W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] bvACDeriv a b u := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba, Filter.EventuallyEq]
  · obtain ⟨hv_ac, hgrad_ae, hv_val⟩ := w1p_intervalRep_props hab U
    exact hgrad_ae.trans (MemW11Ioo.deriv_ae_eq_bvACDeriv hab hv_ac (hv_val.trans hU))
@[simp, grind =] theorem memSBV_iff (u : ℝ → ℝ) :
    MemSBV a b u ↔ MemBV volume (iooOpens a b) u ∧ bvCantorPart a b u = 0 := Iff.rfl
@[simp, grind =] theorem memSBV2_iff (u : ℝ → ℝ) :
    MemSBV2 a b u ↔ MemSBV a b u ∧ MemLp (bvACDeriv a b u) 2 (volume.restrict (Ioo a b)) ∧
      (approxJumpSet a b u).Finite := Iff.rfl
/-- Congruence of `MemSBV` under a.e. equality on `(a, b)`. -/
theorem MemSBV.congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂)
    (hu₁ : MemSBV a b u₁) : MemSBV a b u₂ :=
  ⟨(memBV_congr_ae h).mp hu₁.1, by rw [← bvCantorPart_congr_ae h, hu₁.2]⟩
/-- Congruence of `MemSBV2` under a.e. equality on `(a, b)`. -/
theorem MemSBV2.congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂)
    (hu₁ : MemSBV2 a b u₁) : MemSBV2 a b u₂ :=
  ⟨hu₁.1.congr_ae h, by rw [← bvACDeriv_congr_ae h]; exact hu₁.2.1,
    by rw [← approxJumpSet_congr_ae_of_memBV hu₁.1.1 h]; exact hu₁.2.2⟩
/-- Every `W^{1,1}(a, b)` function belongs to `SBV(a, b)`. -/
theorem MemW11Ioo.memSBV {u : ℝ → ℝ} (hu : MemW11Ioo a b u) : MemSBV a b u := by
  refine ⟨hu.memBV, ?_⟩
  rw [bvCantorPart, SignedMeasure.singularContinuousPart_def, ← bvSingularPart,
    hu.bvSingularPart_eq_zero]
  exact ((SignedMeasure.eq_atomicPart_and_diffusePart (add_zero (0 : SignedMeasure (Ioo a b)))
    isPurelyAtomicSignedMeasure_zero isDiffuseSignedMeasure_zero).2).symm
end BVSpaceAPI

end Papers.arxiv_2106_06470
