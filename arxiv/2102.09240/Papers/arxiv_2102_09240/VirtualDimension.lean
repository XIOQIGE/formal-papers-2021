/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Pigazzini, Cenap Ozel, Patrick
   Linker, Saeid Jafari, "On PNDP-manifold", arXiv:2102.09240, https://arxiv.org/abs/2102.09240,
   DOI: https://doi.org/10.33786/pjaa.2021.v08i01(i).011. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Virtual Dimension, Suspension Calculus, and Derived Flat Fibers

Formalization of the suspension/desuspension virtual-dimension calculus (`Definition 1`,
`Definition 2`, fiber bundle total dimension, inverse cartesian product dimension), the smooth
obstruction vector bundle `ObstructionFiber`, and the derived Riemann-flat fiber `F := ℝ^d + E`
with negative-definite metric `g_{ij} = -δ_{ij}` (`Definition 4`, `Important Note 1`) from Section 1
and Section 1.1 of `arXiv:2102.09240` (*On PNDP-manifold*).

## Main declarations

* `Papers.arxiv_2102_09240.VirtualDimCalculus`: algebraic model of spaces equipped with a
  virtual dimension `vdim : α → ℤ` and inverse suspension/desuspension operators `Σ` and `Σ⁻¹`
  shifting `vdim` by `+1` and `-1`, together with `vdim_neg_of_iterSusp_eq_zero` (`Definition 1`),
  `bundleTotalVdim` (`dim E = dim M + dim F`), and `inverseProdVdim`.
* `Papers.arxiv_2102_09240.ObstructionFiber`: smooth finite-rank real vector bundle `E → ℝ^d`
  with fiber rank strictly greater than `d` (`Definition 4`).
* `Papers.arxiv_2102_09240.DerivedFlatFiber`: derived smooth Riemann-flat fiber `F = ℝ^d + E`
  modeled over `EuclideanSpace ℝ (Fin d)` paired with an `ObstructionFiber d` of rank `r > d` and
  virtual dimension `d - r < 0` (`Definition 4`, `Important Note 1`).
* `Papers.arxiv_2102_09240.DerivedFlatFiber.negMetric`: genuine negative-definite smooth
  nondegenerate metric `g_{ij} = -δ_{ij}` on `F.Carrier` with signature `(0, d)` and vanishing
  Riemann curvature, Ricci tensor, and scalar curvature.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2102_09240

section SuspensionCalculus

/-- A virtual-dimension calculus (`Definitions 1` and `2` of `arXiv:2102.09240`, Section 1): a
type `α` equipped with an integer virtual dimension `vdim`, a suspension operator `susp` (`Σ`),
and a two-sided inverse desuspension operator `desusp` (`Σ⁻¹`) raising and lowering virtual
dimension by `1`. -/
structure VirtualDimCalculus (α : Type*) where
  /-- Virtual integer dimension assigned to an element of `α`. -/
  vdim : α → ℤ
  /-- Suspension operator `Σ`. -/
  susp : α → α
  /-- Desuspension operator `Σ⁻¹`. -/
  desusp : α → α
  /-- `susp` is left inverse to `desusp`. -/
  susp_desusp : ∀ x : α, susp (desusp x) = x
  /-- `desusp` is left inverse to `susp`. -/
  desusp_susp : ∀ x : α, desusp (susp x) = x
  /-- Suspension raises virtual dimension by `1` (`Definition 2`). -/
  vdim_susp : ∀ x : α, vdim (susp x) = vdim x + 1

namespace VirtualDimCalculus

variable {α : Type*} (C : VirtualDimCalculus α)

/-- Desuspension lowers virtual dimension by `1` (`Definition 2`). -/
@[simp, grind =]
theorem vdim_desusp (x : α) : C.vdim (C.desusp x) = C.vdim x - 1 := by
  have h := C.vdim_susp (C.desusp x)
  rw [C.susp_desusp] at h
  linarith

/-- `Definition 1`: `x` has virtual dimension `-1` if and only if its suspension `Σ x` has
virtual dimension `0` (the virtual dimension of a point). -/
theorem vdim_eq_neg_one_iff (x : α) : C.vdim x = -1 ↔ C.vdim (C.susp x) = 0 := by
  rw [C.vdim_susp]
  omega

/-- Iterated `k`-fold suspension shifts virtual dimension by `+k`. -/
@[simp]
theorem vdim_iterSusp (k : ℕ) (x : α) : C.vdim (C.susp^[k] x) = C.vdim x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', C.vdim_susp, ih]
    push_cast
    ring

/-- `Definition 1` (inductive negative dimension): if the `k`-fold suspension `Σ^k x` has virtual
dimension `0` (the virtual dimension of a point), then `x` has virtual dimension `-k`. -/
theorem vdim_neg_of_iterSusp_eq_zero {k : ℕ} {x : α} (h : C.vdim (C.susp^[k] x) = 0) :
    C.vdim x = -(k : ℤ) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have hx := ih h
    rw [C.vdim_susp] at hx
    omega

/-- Iterated `k`-fold desuspension shifts virtual dimension by `-k`. -/
@[simp]
theorem vdim_iterDesusp (k : ℕ) (x : α) : C.vdim (C.desusp^[k] x) = C.vdim x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', C.vdim_desusp, ih]
    push_cast
    ring

/-- Applying `k`-fold desuspension to a `0`-dimensional point produces virtual dimension `-k`
(Section 3, `Σ^{n-d}(p)` for `n - d < 0`). -/
theorem vdim_iterDesusp_of_vdim_zero {p : α} (hp : C.vdim p = 0) (k : ℕ) :
    C.vdim (C.desusp^[k] p) = -(k : ℤ) := by
  rw [C.vdim_iterDesusp, hp, zero_sub]

/-- Total virtual dimension of a fiber bundle `E ≅ M × F` (`Section 1`,
`dim E = dim M + dim F`). -/
def bundleTotalVdim (m f : α) : ℤ :=
  C.vdim m + C.vdim f

/-- Unfolding of `bundleTotalVdim`. -/
theorem bundleTotalVdim_def (m f : α) : C.bundleTotalVdim m f = C.vdim m + C.vdim f := by
  rfl

/-- Virtual dimension of an inverse cartesian product `M* ×* F*` (`Section 1`,
`dim (M* ×* F*) = dim M* - dim F*`). -/
def inverseProdVdim (m f : α) : ℤ :=
  C.vdim m - C.vdim f

/-- Unfolding of `inverseProdVdim`. -/
theorem inverseProdVdim_def (m f : α) : C.inverseProdVdim m f = C.vdim m - C.vdim f := by
  rfl

end VirtualDimCalculus

/-- Canonical virtual-dimension calculus on `ℤ` with `susp n = n + 1` and `desusp n = n - 1`. -/
def intVirtualDimCalculus : VirtualDimCalculus ℤ where
  vdim := id
  susp := (· + 1)
  desusp := (· - 1)
  susp_desusp _ := sub_add_cancel _ 1
  desusp_susp _ := add_sub_cancel_right _ 1
  vdim_susp _ := rfl

/-- Evaluation of `intVirtualDimCalculus.vdim`. -/
@[simp]
theorem intVirtualDimCalculus_vdim (n : ℤ) : intVirtualDimCalculus.vdim n = n := by
  rfl

/-- Evaluation of `intVirtualDimCalculus.susp`. -/
@[simp]
theorem intVirtualDimCalculus_susp (n : ℤ) : intVirtualDimCalculus.susp n = n + 1 := by
  rfl

/-- Evaluation of `intVirtualDimCalculus.desusp`. -/
@[simp]
theorem intVirtualDimCalculus_desusp (n : ℤ) : intVirtualDimCalculus.desusp n = n - 1 := by
  rfl

end SuspensionCalculus

section DerivedFiber

/-- A smooth finite-rank real obstruction vector bundle `E → ℝ^d` (`Definition 4` of
`arXiv:2102.09240`) whose model fiber rank strictly exceeds `d`. -/
structure ObstructionFiber (d : ℕ) where
  /-- Model vector space of the obstruction bundle fibers. -/
  Model : Type
  /-- Normed additive commutative group structure on `Model`. -/
  [normedAddCommGroup : NormedAddCommGroup Model]
  /-- Real normed space structure on `Model`. -/
  [normedSpace : NormedSpace ℝ Model]
  /-- Finite-dimensionality of `Model`. -/
  [finiteDimensional : FiniteDimensional ℝ Model]
  /-- Fiber family `E : ℝ^d → Type` over `EuclideanSpace ℝ (Fin d)`. -/
  Bundle : EuclideanSpace ℝ (Fin d) → Type
  /-- Fiberwise topological space structure on `Bundle x`. -/
  [topologicalSpace : ∀ x, TopologicalSpace (Bundle x)]
  /-- Fiberwise additive commutative monoid structure on `Bundle x`. -/
  [addCommMonoid : ∀ x, AddCommMonoid (Bundle x)]
  /-- Fiberwise real module structure on `Bundle x`. -/
  [module : ∀ x, Module ℝ (Bundle x)]
  /-- Topological space structure on the total space of the obstruction bundle. -/
  [totalSpaceTopologicalSpace : TopologicalSpace (_root_.Bundle.TotalSpace Model Bundle)]
  /-- Fiber bundle structure on `Bundle`. -/
  [fiberBundle : FiberBundle Model Bundle]
  /-- Vector bundle structure on `Bundle`. -/
  [vectorBundle : VectorBundle ℝ Model Bundle]
  /-- Smooth vector bundle structure on `Bundle` over `ℝ^d`. -/
  [contMDiffVectorBundle : ContMDiffVectorBundle ∞ Model Bundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))]
  /-- The rank of the obstruction bundle exceeds `d` (`rank(E) > d`). -/
  dim_lt_rank : d < Module.finrank ℝ Model

attribute [local instance] ObstructionFiber.normedAddCommGroup ObstructionFiber.normedSpace
  ObstructionFiber.finiteDimensional ObstructionFiber.topologicalSpace
  ObstructionFiber.addCommMonoid ObstructionFiber.module
  ObstructionFiber.totalSpaceTopologicalSpace ObstructionFiber.fiberBundle
  ObstructionFiber.vectorBundle ObstructionFiber.contMDiffVectorBundle

namespace ObstructionFiber

/-- Rank (fiber dimension) of an obstruction vector bundle `E → ℝ^d`. -/
def rank {d : ℕ} (E : ObstructionFiber d) : ℕ :=
  Module.finrank ℝ E.Model

/-- Unfolding of `ObstructionFiber.rank`. -/
theorem rank_def {d : ℕ} (E : ObstructionFiber d) :
    E.rank = Module.finrank ℝ E.Model := by
  rfl

/-- Total space of an obstruction vector bundle `E → ℝ^d`. -/
abbrev TotalSpace {d : ℕ} (E : ObstructionFiber d) : Type :=
  _root_.Bundle.TotalSpace E.Model E.Bundle

/-- Trivial smooth obstruction vector bundle `ℝ^d × ℝ^r → ℝ^d` of rank `r > d`. -/
def trivial (d r : ℕ) (hdr : d < r) : ObstructionFiber d where
  Model := EuclideanSpace ℝ (Fin r)
  Bundle := _root_.Bundle.Trivial (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin r))
  dim_lt_rank := by simpa using hdr

/-- The rank of `ObstructionFiber.trivial d r hdr` equals `r`. -/
@[simp]
theorem rank_trivial (d r : ℕ) (hdr : d < r) :
    (ObstructionFiber.trivial d r hdr).rank = r := by
  rw [rank, trivial]
  simp

end ObstructionFiber

/-- A derived Riemann-flat fiber `F := ℝ^d + E` (`Definition 4` and `Important Note 1` of
`arXiv:2102.09240`): an underlying flat Euclidean space `EuclideanSpace ℝ (Fin d)` paired with
a smooth obstruction vector bundle `E → ℝ^d` of rank `rank(E) > d`, yielding virtual dimension
`d - rank(E) < 0`. -/
structure DerivedFlatFiber where
  /-- Dimension `d` of the underlying flat Euclidean space `ℝ^d`. -/
  baseDim : ℕ
  /-- Smooth obstruction vector bundle `E → ℝ^d` of rank strictly exceeding `baseDim`. -/
  obstruction : ObstructionFiber baseDim

namespace DerivedFlatFiber

/-- Rank of the obstruction vector bundle `E → ℝ^d`. -/
def obstructionRank (F : DerivedFlatFiber) : ℕ :=
  F.obstruction.rank

/-- Unfolding of `DerivedFlatFiber.obstructionRank`. -/
theorem obstructionRank_def (F : DerivedFlatFiber) :
    F.obstructionRank = F.obstruction.rank := by
  rfl

/-- The obstruction bundle rank exceeds `baseDim`, making the virtual dimension negative. -/
theorem baseDim_lt_obstructionRank (F : DerivedFlatFiber) :
    F.baseDim < F.obstructionRank :=
  F.obstruction.dim_lt_rank

/-- Underlying smooth flat Euclidean manifold `EuclideanSpace ℝ (Fin F.baseDim)` on which all
Riemannian operations of `F` are computed (`Important Note 1`). -/
abbrev Carrier (F : DerivedFlatFiber) : Type :=
  EuclideanSpace ℝ (Fin F.baseDim)

/-- Virtual dimension `m = d - rank(E)` of the derived fiber `F = ℝ^d + E` (`Definition 4`). -/
def virtualDim (F : DerivedFlatFiber) : ℤ :=
  (F.baseDim : ℤ) - (F.obstructionRank : ℤ)

/-- Unfolding of `DerivedFlatFiber.virtualDim`. -/
theorem virtualDim_def (F : DerivedFlatFiber) :
    F.virtualDim = (F.baseDim : ℤ) - (F.obstructionRank : ℤ) := by
  rfl

/-- The virtual dimension of a derived flat fiber is strictly negative. -/
theorem virtualDim_neg (F : DerivedFlatFiber) : F.virtualDim < 0 := by
  rw [virtualDim_def]
  have h : (F.baseDim : ℤ) < (F.obstructionRank : ℤ) :=
    Int.ofNat_lt.mpr F.baseDim_lt_obstructionRank
  linarith

/-- Total virtual dimension `n + m` of a warped product `(B, g) ×_f F` over an `n`-dimensional
base manifold `B`. -/
def totalVirtualDim (F : DerivedFlatFiber) (baseManifoldDim : ℕ) : ℤ :=
  (baseManifoldDim : ℤ) + F.virtualDim

/-- Unfolding of `DerivedFlatFiber.totalVirtualDim`. -/
theorem totalVirtualDim_def (F : DerivedFlatFiber) (baseManifoldDim : ℕ) :
    F.totalVirtualDim baseManifoldDim = (baseManifoldDim : ℤ) + F.virtualDim := by
  rfl

/-- Symmetric derived flat fiber `ℝ^d + E` with `rank(E) = 2d` and `d > 0`, having virtual
dimension `m = -d` (`Definition 4`). -/
def symmetric (d : ℕ) (hd : 0 < d) : DerivedFlatFiber where
  baseDim := d
  obstruction := ObstructionFiber.trivial d (2 * d) (by omega)

/-- Base dimension of `DerivedFlatFiber.symmetric d hd`. -/
@[simp]
theorem baseDim_symmetric (d : ℕ) (hd : 0 < d) :
    (symmetric d hd).baseDim = d := by
  rfl

/-- Obstruction bundle rank of `DerivedFlatFiber.symmetric d hd`. -/
@[simp]
theorem obstructionRank_symmetric (d : ℕ) (hd : 0 < d) :
    (symmetric d hd).obstructionRank = 2 * d := by
  simp [obstructionRank, symmetric]

/-- The symmetric derived flat fiber of base dimension `d` has virtual dimension `-d`. -/
@[simp]
theorem virtualDim_symmetric (d : ℕ) (hd : 0 < d) :
    (symmetric d hd).virtualDim = -(d : ℤ) := by
  simp [virtualDim]
  ring

/-- For a symmetric derived flat fiber (`rank(E) = 2d`), the total virtual dimension over an
`n`-dimensional base equals `n - d`. -/
@[simp]
theorem totalVirtualDim_symmetric (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (symmetric d hd).totalVirtualDim n = (n : ℤ) - (d : ℤ) := by
  simp [totalVirtualDim, sub_eq_add_neg]

private theorem negInnerSL_isSymm (F : DerivedFlatFiber) :
    (-innerSL ℝ (E := F.Carrier)).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    change -((innerSL ℝ (E := F.Carrier) u) v) = -((innerSL ℝ (E := F.Carrier) v) u)
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]⟩

private theorem negInnerSL_nondegenerate (F : DerivedFlatFiber) :
    (-innerSL ℝ (E := F.Carrier)).toBilinForm.Nondegenerate := by
  constructor <;>
  · intro u hu
    by_contra hu0
    have hpos : 0 < inner ℝ u u := real_inner_self_pos.mpr hu0
    have h0 : (-innerSL ℝ (E := F.Carrier)).toBilinForm u u = 0 := hu u
    change -((innerSL ℝ (E := F.Carrier) u) u) = 0 at h0
    rw [innerSL_apply_apply, neg_eq_zero] at h0
    exact hpos.ne' h0

/-- Negative-definite smooth nondegenerate metric `g_{ij} = -δ_{ij}` on `F.Carrier`
(`Definition 4` and `Important Note 1`). -/
def negMetric (F : DerivedFlatFiber) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, F.Carrier)) (M := F.Carrier) :=
  TauCeti.Manifold.constNondegenerateMetric (-innerSL ℝ (E := F.Carrier))
    (negInnerSL_isSymm F) (negInnerSL_nondegenerate F)

/-- Pointwise evaluation of `DerivedFlatFiber.negMetric`: `g_x(u, v) = -⟪u, v⟫`. -/
@[simp, grind =]
theorem negMetric_apply (F : DerivedFlatFiber) (x : F.Carrier)
    (u v : TangentSpace 𝓘(ℝ, F.Carrier) x) :
    F.negMetric x u v = -inner ℝ u v := by
  let u' : F.Carrier := u
  let v' : F.Carrier := v
  have h := TauCeti.Manifold.constNondegenerateMetric_apply
    (-innerSL ℝ (E := F.Carrier)) (negInnerSL_isSymm F) (negInnerSL_nondegenerate F) x u' v'
  change TauCeti.Manifold.constNondegenerateMetric (-innerSL ℝ (E := F.Carrier))
    (negInnerSL_isSymm F) (negInnerSL_nondegenerate F) x u' v' = -inner ℝ u' v'
  rw [h]
  change -((innerSL ℝ (E := F.Carrier) u') v') = -inner ℝ u' v'
  rw [innerSL_apply_apply, real_inner_comm]

/-- `DerivedFlatFiber.negMetric` equals the negation of the canonical Euclidean Riemannian
bundle metric on `F.Carrier`. -/
theorem negMetric_eq_negNondegenerateMetric (F : DerivedFlatFiber) :
    F.negMetric =
      TauCeti.Manifold.negNondegenerateMetric
        (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
          𝓘(ℝ, F.Carrier) F.Carrier) := by
  ext x u v
  rw [F.negMetric_apply, TauCeti.Manifold.negNondegenerateMetric_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]

/-- Pointwise signature of `DerivedFlatFiber.negMetric` is `(0, F.baseDim)` (negative-definite). -/
@[simp, grind =]
theorem negMetric_signature (F : DerivedFlatFiber) (x : F.Carrier) :
    F.negMetric.signature x = (0, F.baseDim) := by
  rw [F.negMetric_eq_negNondegenerateMetric, TauCeti.Manifold.signature_negNondegenerateMetric]
  let g₀ := TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
    𝓘(ℝ, F.Carrier) F.Carrier
  let Q : QuadraticForm ℝ (TangentSpace 𝓘(ℝ, F.Carrier) x) :=
    (g₀ x).toBilinForm.toQuadraticMap
  have hpos : Q.PosDef := fun v hv ↦ by
    change 0 < g₀ x v v
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    exact real_inner_self_pos.mpr hv
  have hneg0 : _root_.sigNeg Q = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q).mp hpos |>.1
  have hnd : Q.Nondegenerate :=
    (g₀.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g₀.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
  rw [hneg0, add_zero] at hsum
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, F.Carrier) x) = F.baseDim := by
    change Module.finrank ℝ F.Carrier = F.baseDim
    simp
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd]
    exact hneg0
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, hsum, hfin]

/-- `DerivedFlatFiber.negMetric` has vanishing Levi-Civita Riemann curvature tensor. -/
theorem negMetric_curvatureTensor_eq_zero (F : DerivedFlatFiber) (x : F.Carrier) :
    F.negMetric.leviCivitaConnection.curvatureTensor x = 0 :=
  TauCeti.Manifold.curvatureTensor_constNondegenerateMetric (-innerSL ℝ (E := F.Carrier))
    (negInnerSL_isSymm F) (negInnerSL_nondegenerate F) x

/-- `DerivedFlatFiber.negMetric` has vanishing Levi-Civita Ricci curvature tensor (`Ric = 0`). -/
theorem negMetric_ricciTensor_eq_zero (F : DerivedFlatFiber) (x : F.Carrier) :
    F.negMetric.leviCivitaConnection.ricciTensor x = 0 :=
  TauCeti.Manifold.ricciTensor_constNondegenerateMetric (-innerSL ℝ (E := F.Carrier))
    (negInnerSL_isSymm F) (negInnerSL_nondegenerate F) x

/-- `DerivedFlatFiber.negMetric` has vanishing Levi-Civita scalar curvature (`R = 0`). -/
theorem negMetric_scalarCurvature_eq_zero (F : DerivedFlatFiber) (x : F.Carrier) :
    F.negMetric.scalarCurvature F.negMetric.leviCivitaConnection x = 0 :=
  TauCeti.Manifold.scalarCurvature_constNondegenerateMetric (-innerSL ℝ (E := F.Carrier))
    (negInnerSL_isSymm F) (negInnerSL_nondegenerate F) x

/-- Negative-signature coordinate pairing `g_x(u, v) = -⟪u, v⟫ = -∑ᵢ uᵢ vᵢ` on the tangent
space of `F` (`Important Note 1`). -/
def fiberNegInner (F : DerivedFlatFiber) (x : F.Carrier)
    (u v : TangentSpace 𝓘(ℝ, F.Carrier) x) : ℝ :=
  F.negMetric x u v

/-- Unfolding of `DerivedFlatFiber.fiberNegInner`. -/
theorem fiberNegInner_def (F : DerivedFlatFiber) (x : F.Carrier)
    (u v : TangentSpace 𝓘(ℝ, F.Carrier) x) :
    F.fiberNegInner x u v = F.negMetric x u v := by
  rfl

/-- Evaluation of `fiberNegInner` in standard orthonormal coordinates. -/
theorem fiberNegInner_eq_neg_sum (F : DerivedFlatFiber) (x : F.Carrier)
    (u v : F.Carrier) :
    F.fiberNegInner x u v = -∑ i : Fin F.baseDim, v.ofLp i * u.ofLp i := by
  let u' : TangentSpace 𝓘(ℝ, F.Carrier) x := u
  let v' : TangentSpace 𝓘(ℝ, F.Carrier) x := v
  have h : F.fiberNegInner x u v = F.negMetric x u' v' := rfl
  rw [h, F.negMetric_apply]
  change -inner ℝ u v = _
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]

/-- The underlying Euclidean fiber `F.Carrier` has vanishing Ricci curvature tensor
(`ddot{Ric} = 0` in `Definition 4` and `Important Note 1`). -/
theorem ricciTensor_eq_zero (F : DerivedFlatFiber) (x : F.Carrier) :
    (leviCivitaConnection 𝓘(ℝ, F.Carrier) F.Carrier).ricciTensor x = 0 :=
  TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space x

/-- The underlying Euclidean fiber `F.Carrier` has vanishing scalar curvature (`ddot{R} = 0`). -/
theorem scalarCurvature_eq_zero (F : DerivedFlatFiber) (x : F.Carrier) :
    (leviCivitaConnection 𝓘(ℝ, F.Carrier) F.Carrier).scalarCurvature x = 0 :=
  TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space x

end DerivedFlatFiber

end DerivedFiber

end Papers.arxiv_2102_09240
