module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Legatiuk, "Mathematical modelling by
   help of category theory: models and relations between them", arXiv:2108.06288 (v1),
   https://arxiv.org/abs/2108.06288. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2108_06288.Convertible
public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.VecNotation

/-!
# Linear Elasticity: Convertible Tensor, Lamé, and Quaternionic Formulations

This module formalizes the Section 4 linear elasticity example of Dmitrii Legatiuk,
*"Mathematical modelling by help of category theory: models and relations between them"*
(`arXiv:2108.06288` v1, lines 340–392), instantiating the convertible-models framework on genuine
three-dimensional PDE formulations on `ℝ³ = EuclideanSpace ℝ (Fin 3)` and `ℍ = Quaternion ℝ`.

Three formulations of 3D static isotropic linear elasticity (with Lamé parameters `μ`, `λ`,
Poisson's ratio `ν`, density `ρ`, and body force `K : ℝ³ → Fin 3 → ℝ`) are defined on `C²`
displacement fields `u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ`:
1. **Tensor system** (Section 4, Equation (1), `Elasticity.SatisfiesTensorSystem`):
   infinitesimal symmetric strain `ε = (1/2)(∇u + (∇u)ᵀ)`, Hooke's constitutive law
   `σ = 2μ ((ν / (1 - 2ν)) (div u) E + ε)`, and equilibrium `div σ + ρ K = 0`.
2. **Lamé equation** (Section 4, Equation (2), `Elasticity.SatisfiesLameEquation`):
   `μ Δu + (λ + μ) grad (div u) + ρ K = 0`, where `λ = 2μν / (1 - 2ν)`.
3. **Quaternionic Dirac formulation** (Section 4, Equation (3),
   `Elasticity.SatisfiesQuaternionicEquation`, homogeneous pure-vector case `K = 0`):
   `D M⁻¹ D u = 0` with `D = ∑_{k=1}^3 e_k ∂_k` and `M⁻¹(q₀ + q⃗) = (2(m - 1) / (m - 2)) q₀ + q⃗`,
   `m = ν⁻¹`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_06288.Elasticity`:

- `Elasticity.partialDeriv3`, `Elasticity.partialDeriv3₂`, `Elasticity.grad3`, `Elasticity.div3`,
  `Elasticity.laplacian3`, `Elasticity.strainTensor`, `Elasticity.stressTensor`,
  `Elasticity.tensorDiv3`: first- and second-order 3D spatial differential operators and symmetric
  strain/stress tensors on `ℝ³`.
- `Elasticity.SatisfiesTensorSystem`, `Elasticity.SatisfiesLameEquation`: the tensor elasticity
  system (`B₁`) and Lamé equation (`B₂`).
- `Elasticity.satisfiesTensorSystem_iff_satisfiesLameEquation`: exact PDE equivalence between `B₁`
  and `B₂` for `C²` displacement fields (`1 - 2ν ≠ 0`, `λ = 2μν / (1 - 2ν)`).
- `Elasticity.dirac3`, `Elasticity.paperMulOp`, `Elasticity.repairedMulOp`,
  `Elasticity.SatisfiesPaperQuaternionicEquation`, `Elasticity.SatisfiesQuaternionicEquation`:
  3D quaternionic Dirac operator and both the paper's `D M D u = 0` and repaired `D M⁻¹ D u = 0`
  formulations (`B₃`).
- `Elasticity.dirac3_quatScalarMulOp_dirac3_components`,
  `Elasticity.satisfiesQuaternionicEquation_iff_satisfiesLameEquation`: exact component formula and
  PDE equivalence between the homogeneous Lamé equation (`K = 0`) and `D M⁻¹ D u = 0`.
- `Elasticity.counterexampleDisplacement`, `Elasticity.paperQuaternionic_counterexample`: explicit
  smooth (`C²`) elastic solution `u(x₁, x₂, x₃) = (x₁² - 3 x₂², 0, 0)` satisfying `B₁`, `B₂`, and
  `D M⁻¹ D u = 0` at `μ = 1`, `ν = 1/4`, `λ = 1`, `K = 0`, for which the literal `D M D u = 0`
  fails (`imI = 16/3 ≠ 0`).
- `Elasticity.elasticity_mutuallyConvertible`: mutual convertibility (natural isomorphisms of `C²`
  solution-set functors for `K = 0`) over the linear-elasticity assumption set.

## Source correspondence

Compiled source: `Mathematics_Legatiuk.tex` (`arXiv:2108.06288` v1).

- Equation (1) (Section 4, lines 341–348):
  `Elasticity.strainTensor`, `Elasticity.stressTensor`, `Elasticity.SatisfiesTensorSystem`.
- Equation (2) (Section 4, lines 350–353):
  `Elasticity.SatisfiesLameEquation`, `Elasticity.satisfiesTensorSystem_iff_satisfiesLameEquation`.
- Equation (3) (Section 4, lines 355–363):
  `Elasticity.dirac3`, `Elasticity.paperMulOp`, `Elasticity.repairedMulOp`,
  `Elasticity.SatisfiesPaperQuaternionicEquation`, `Elasticity.SatisfiesQuaternionicEquation`,
  `Elasticity.satisfiesQuaternionicEquation_iff_satisfiesLameEquation`,
  `Elasticity.paperQuaternionic_counterexample`.
- Section 4, elasticity convertibility diagram (lines 364–392):
  `Elasticity.elasticityModelCategory`, `Elasticity.tensorFunctor`, `Elasticity.lameFunctor`,
  `Elasticity.quaternionicFunctor`, `Elasticity.elasticity_mutuallyConvertible`.

## Formalization notes

See `README.md#formalization-notes` for Section 4, Equation (3) (lines 355–362):
the equation writes `D M D u = 0` with `M u := ((m - 2) / (2(m - 1))) u₀ + u⃗` (and omits body
force `K` and the pure-vector condition `u₀ = 0`), whereas the Lamé operator corresponds to
`D M⁻¹ D u = 0` with factor `2(m - 1) / (m - 2)` (`paperQuaternionic_counterexample` and
`satisfiesQuaternionicEquation_iff_satisfiesLameEquation`).
-/

@[expose] public section

open scoped Quaternion
open TauCeti

namespace Papers.arxiv_2108_06288

namespace Elasticity

/-! ### 1. Differential Operators on `ℝ³` -/

/-- The 3D Euclidean coordinate space `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
abbrev Space3 := CoordinateSpace 3

/-- First-order partial derivative `∂_k f` of a function on `ℝ³`. -/
noncomputable def partialDeriv3 (k : Fin 3) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Space3 → A) : Space3 → A :=
  coordinateDeriv [k] f

/-- Second-order partial derivative `∂_j ∂_k f` of a function on `ℝ³`. -/
noncomputable def partialDeriv3₂ (j k : Fin 3) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Space3 → A) : Space3 → A :=
  coordinateDeriv [j, k] f

/-- Definitional formula for `Elasticity.partialDeriv3`. -/
theorem partialDeriv3_def (k : Fin 3) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Space3 → A) : partialDeriv3 k f = coordinateDeriv [k] f := rfl

/-- Definitional formula for `Elasticity.partialDeriv3₂`. -/
theorem partialDeriv3₂_def (j k : Fin 3) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Space3 → A) : partialDeriv3₂ j k f = coordinateDeriv [j, k] f := rfl

/-- Composition of two first-order partial derivatives gives the second-order partial derivative.
-/
@[simp, grind =]
theorem partialDeriv3_comp (j k : Fin 3) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Space3 → A) :
    partialDeriv3 j (partialDeriv3 k f) = partialDeriv3₂ j k f := by
  simpa [partialDeriv3, partialDeriv3₂] using (coordinateDeriv_append [j] [k] f).symm

/-- Symmetry of mixed second partial derivatives on `ℝ³` for `C²` functions. -/
theorem partialDeriv3₂_comm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Space3 → A} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : Space3) :
    partialDeriv3₂ j k f x = partialDeriv3₂ k j f x :=
  coordinateDeriv_pair_comm hf j k x

/-- Gradient `∇g : ℝ³ → (Fin 3 → ℝ)` of a scalar field `g : ℝ³ → ℝ`. -/
noncomputable def grad3 (g : Space3 → ℝ) (x : Space3) (i : Fin 3) : ℝ :=
  partialDeriv3 i g x

/-- Divergence `div u = ∑_k ∂_k u_k` of a 3D vector field `u : ℝ³ → Fin 3 → ℝ`. -/
noncomputable def div3 (u : Space3 → Fin 3 → ℝ) (x : Space3) : ℝ :=
  ∑ k : Fin 3, partialDeriv3 k (fun y ↦ u y k) x

/-- Componentwise Laplacian `Δu_i = ∑_k ∂_k² u_i` of a 3D vector field `u`. -/
noncomputable def laplacian3 (u : Space3 → Fin 3 → ℝ) (x : Space3) (i : Fin 3) : ℝ :=
  ∑ k : Fin 3, partialDeriv3₂ k k (fun y ↦ u y i) x

/-- Infinitesimal symmetric strain tensor `ε_{ij} = (1/2)(∂_j u_i + ∂_i u_j)`
(`\label{elasticity_tensor_version}`, second equation). -/
noncomputable def strainTensor (u : Space3 → Fin 3 → ℝ) (x : Space3) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (partialDeriv3 j (fun y ↦ u y i) x + partialDeriv3 i (fun y ↦ u y j) x)

/-- Hooke's linear-elastic stress tensor
`σ_{ij} = 2μ ((ν / (1 - 2ν)) (div u) δ_{ij} + ε_{ij})`
(`\label{elasticity_tensor_version}`, third equation). -/
noncomputable def stressTensor (μ ν : ℝ) (u : Space3 → Fin 3 → ℝ) (x : Space3) (i j : Fin 3) : ℝ :=
  2 * μ * ((ν / (1 - 2 * ν)) * div3 u x * (if i = j then 1 else 0) + strainTensor u x i j)

/-- Row-wise divergence `(div σ)_i = ∑_j ∂_j σ_{ij}` of a 3×3 tensor field `σ`. -/
noncomputable def tensorDiv3 (σ : Space3 → Fin 3 → Fin 3 → ℝ) (x : Space3) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, partialDeriv3 j (fun y ↦ σ y i j) x

/-- Symmetry of the infinitesimal strain tensor `ε_{ij} = ε_{ji}`. -/
theorem strainTensor_symm (u : Space3 → Fin 3 → ℝ) (x : Space3) (i j : Fin 3) :
    strainTensor u x i j = strainTensor u x j i := by
  simp [strainTensor, add_comm]

/-- Symmetry of the Hooke stress tensor `σ_{ij} = σ_{ji}`. -/
theorem stressTensor_symm (μ ν : ℝ) (u : Space3 → Fin 3 → ℝ) (x : Space3) (i j : Fin 3) :
    stressTensor μ ν u x i j = stressTensor μ ν u x j i := by
  simp [stressTensor, strainTensor_symm, eq_comm]

/-! ### 2. Tensor System (B₁) and Lamé Equation (B₂) -/

/-- **Tensor formulation of static linear elasticity** (`\label{elasticity_tensor_version}`,
`B₁`): `u` satisfies `div σ + ρ K = 0` everywhere on `ℝ³`, where `σ` is the Hooke stress tensor
built from the symmetric strain tensor `ε(u)` and `ϑ = div u`. -/
def SatisfiesTensorSystem (μ ν ρ : ℝ) (K : Space3 → Fin 3 → ℝ) (u : Space3 → Fin 3 → ℝ) : Prop :=
  ∀ (x : Space3) (i : Fin 3),
    tensorDiv3 (stressTensor μ ν u) x i + ρ * K x i = 0

/-- **Lamé formulation of static linear elasticity** (`\label{lame_equation}`, `B₂`):
`μ Δu + (λ + μ) grad (div u) + ρ K = 0` everywhere on `ℝ³`. -/
def SatisfiesLameEquation (μ lam ρ : ℝ) (K : Space3 → Fin 3 → ℝ) (u : Space3 → Fin 3 → ℝ) : Prop :=
  ∀ (x : Space3) (i : Fin 3),
    μ * laplacian3 u x i + (lam + μ) * grad3 (div3 u) x i + ρ * K x i = 0

/-- Definitional formula for `Elasticity.SatisfiesTensorSystem`. -/
theorem satisfiesTensorSystem_def (μ ν ρ : ℝ) (K u : Space3 → Fin 3 → ℝ) :
    SatisfiesTensorSystem μ ν ρ K u =
      ∀ (x : Space3) (i : Fin 3), tensorDiv3 (stressTensor μ ν u) x i + ρ * K x i = 0 := rfl

/-- Definitional formula for `Elasticity.SatisfiesLameEquation`. -/
theorem satisfiesLameEquation_def (μ lam ρ : ℝ) (K u : Space3 → Fin 3 → ℝ) :
    SatisfiesLameEquation μ lam ρ K u =
      ∀ (x : Space3) (i : Fin 3),
        μ * laplacian3 u x i + (lam + μ) * grad3 (div3 u) x i + ρ * K x i = 0 := rfl

private theorem contDiff_coord {u : Space3 → Fin 3 → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 3) :
    ContDiff ℝ 2 (fun x ↦ u x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hu

private theorem contDiff_partialDeriv3 {f : Space3 → ℝ} (hf : ContDiff ℝ 2 f) (k : Fin 3) :
    ContDiff ℝ 1 (partialDeriv3 k f) :=
  hf.coordinateDeriv_of_le [k] (by norm_num)

private theorem partialDeriv3_const_mul (c : ℝ) (f : Space3 → ℝ) (k : Fin 3) (x : Space3) :
    partialDeriv3 k (fun y ↦ c * f y) x = c * partialDeriv3 k f x := by
  have h := congrFun (coordinateDeriv_const_smul [k] f c) x
  exact h

private theorem partialDeriv3_add {f g : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (k : Fin 3) (x : Space3) :
    partialDeriv3 k (fun y ↦ f y + g y) x = partialDeriv3 k f x + partialDeriv3 k g x := by
  exact congrFun (coordinateDeriv_add [k] (by simpa using hf) (by simpa using hg)) x

private theorem partialDeriv3_sum {ι : Type*} (s : Finset ι) {f : ι → Space3 → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ 1 (f a)) (k : Fin 3) (x : Space3) :
    partialDeriv3 k (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, partialDeriv3 k (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact congrFun (coordinateDeriv_zero (n := 3) (A := ℝ) [k]) x
  | @insert a s ha ih =>
    have hfa : ContDiff ℝ 1 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, ContDiff ℝ 1 (f b) := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum : ContDiff ℝ 1 (fun y ↦ ∑ b ∈ s, f b y) :=
      ContDiff.sum fun b hb ↦ hfs b hb
    have hfun : (fun y ↦ ∑ b ∈ insert a s, f b y) = fun y ↦ f a y + ∑ b ∈ s, f b y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, partialDeriv3_add hfa hsum, Finset.sum_insert ha, ih hfs]

/-- Exact differential operator identity connecting the tensor elasticity divergence `div σ` to
the Lamé operator `μ Δu + (λ + μ) grad (div u)` for any `C²` displacement field `u`, whenever
`1 - 2ν ≠ 0` and `λ = 2μν / (1 - 2ν)`. -/
theorem tensorDiv3_stressTensor_eq_lame {μ ν lam : ℝ} (hν : 1 - 2 * ν ≠ 0)
    (hlam : lam = 2 * μ * ν / (1 - 2 * ν))
    {u : Space3 → Fin 3 → ℝ} (hu : ContDiff ℝ 2 u) (x : Space3) (i : Fin 3) :
    tensorDiv3 (stressTensor μ ν u) x i =
      μ * laplacian3 u x i + (lam + μ) * grad3 (div3 u) x i := by
  have hc : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ u y k) := fun k ↦ contDiff_coord hu k
  have hp : ∀ j k : Fin 3, ContDiff ℝ 1 (partialDeriv3 j (fun y ↦ u y k)) :=
    fun j k ↦ contDiff_partialDeriv3 (hc k) j
  have hdiv : ContDiff ℝ 1 (div3 u) :=
    ContDiff.sum fun k _ ↦ hp k k
  have hgrad : grad3 (div3 u) x i = ∑ k : Fin 3, partialDeriv3₂ i k (fun y ↦ u y k) x := by
    unfold grad3 div3
    simp_rw [← partialDeriv3_comp]
    exact partialDeriv3_sum Finset.univ (fun k _ ↦ hp k k) i x
  have hterm : ∀ j : Fin 3,
      partialDeriv3 j (fun y ↦ stressTensor μ ν u y i j) x =
        lam * (if i = j then 1 else 0) * partialDeriv3 j (div3 u) x +
          μ * (partialDeriv3₂ j j (fun y ↦ u y i) x + partialDeriv3₂ j i (fun y ↦ u y j) x) := by
    intro j
    have hstrain : ContDiff ℝ 1 (fun y ↦ strainTensor u y i j) := by
      unfold strainTensor
      exact ((hp j i).add (hp i j)).const_smul (1 / 2 : ℝ)
    have hfirst : ContDiff ℝ 1
        (fun y ↦ (ν / (1 - 2 * ν)) * div3 u y * (if i = j then 1 else 0)) := by
      have h1 : ContDiff ℝ 1
          (fun y ↦ ((ν / (1 - 2 * ν)) * (if i = j then 1 else 0)) * div3 u y) := by
        simpa [smul_eq_mul] using
          hdiv.const_smul ((ν / (1 - 2 * ν)) * (if i = j then 1 else 0))
      convert h1 using 1
      ext y; ring
    have hfun : (fun y ↦ stressTensor μ ν u y i j) =
        fun y ↦ (2 * μ) * ((ν / (1 - 2 * ν)) * div3 u y * (if i = j then 1 else 0) +
          strainTensor u y i j) := rfl
    rw [hfun, partialDeriv3_const_mul (2 * μ), partialDeriv3_add hfirst hstrain]
    have hd1 : partialDeriv3 j
        (fun y ↦ (ν / (1 - 2 * ν)) * div3 u y * (if i = j then 1 else 0)) x =
        ((ν / (1 - 2 * ν)) * (if i = j then 1 else 0)) * partialDeriv3 j (div3 u) x := by
      have hfun1 : (fun y ↦ (ν / (1 - 2 * ν)) * div3 u y * (if i = j then 1 else 0)) =
          fun y ↦ ((ν / (1 - 2 * ν)) * (if i = j then 1 else 0)) * div3 u y := by
        ext y; ring
      rw [hfun1, partialDeriv3_const_mul]
    have hd2 : partialDeriv3 j (fun y ↦ strainTensor u y i j) x =
        (1 / 2 : ℝ) * (partialDeriv3₂ j j (fun y ↦ u y i) x +
          partialDeriv3₂ j i (fun y ↦ u y j) x) := by
      unfold strainTensor
      rw [partialDeriv3_const_mul (1 / 2), partialDeriv3_add (hp j i) (hp i j)]
      simp_rw [← partialDeriv3_comp]
    rw [hd1, hd2, hlam]
    field_simp [hν]
  unfold tensorDiv3 laplacian3
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]
  have hsum1 : ∑ j : Fin 3, lam * (if i = j then 1 else 0) * partialDeriv3 j (div3 u) x =
      lam * grad3 (div3 u) x i := by
    have : ∀ j : Fin 3, lam * (if i = j then 1 else 0) * partialDeriv3 j (div3 u) x =
        if j = i then lam * grad3 (div3 u) x i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [grad3]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl fun j _ ↦ this j]
    simp
  have hsum2 : ∑ j : Fin 3,
      μ * (partialDeriv3₂ j j (fun y ↦ u y i) x + partialDeriv3₂ j i (fun y ↦ u y j) x) =
      μ * (∑ j : Fin 3, partialDeriv3₂ j j (fun y ↦ u y i) x) +
        μ * grad3 (div3 u) x i := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, hgrad]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact partialDeriv3₂_comm (hc j) j i x
  rw [hsum1, hsum2]
  ring

/-- **Convertibility of Tensor and Lamé Formulations** (Section 4, lines 340–353):
for any `C²` displacement field `u : ℝ³ → Fin 3 → ℝ`, the tensor elasticity system `B₁` and the
Lamé equation `B₂` are strictly equivalent whenever `1 - 2ν ≠ 0` and `λ = 2μν / (1 - 2ν)`. -/
theorem satisfiesTensorSystem_iff_satisfiesLameEquation {μ ν lam ρ : ℝ} (hν : 1 - 2 * ν ≠ 0)
    (hlam : lam = 2 * μ * ν / (1 - 2 * ν)) {K u : Space3 → Fin 3 → ℝ} (hu : ContDiff ℝ 2 u) :
    SatisfiesTensorSystem μ ν ρ K u ↔ SatisfiesLameEquation μ lam ρ K u := by
  unfold SatisfiesTensorSystem SatisfiesLameEquation
  constructor <;> intro h x i
  · rw [← tensorDiv3_stressTensor_eq_lame hν hlam hu x i]; exact h x i
  · rw [tensorDiv3_stressTensor_eq_lame hν hlam hu x i]; exact h x i

/-! ### 3. Quaternionic Dirac Formulation (B₃), Source Discrepancy, and Repair -/

/-- Embed a 3D vector field `u : ℝ³ → Fin 3 → ℝ` as a pure-imaginary quaternion field
`0 + u₀ i + u₁ j + u₂ k`. -/
def toPureQuat (u : Space3 → Fin 3 → ℝ) (x : Space3) : ℍ :=
  ⟨0, u x 0, u x 1, u x 2⟩

/-- The 3D quaternionic Dirac operator `D q = e₁ ∂₁ q + e₂ ∂₂ q + e₃ ∂₃ q`
(`\label{elasticity_quaternionic}`). -/
noncomputable def dirac3 (q : Space3 → ℍ) (x : Space3) : ℍ :=
  (⟨0, 1, 0, 0⟩ : ℍ) * partialDeriv3 0 q x +
    (⟨0, 0, 1, 0⟩ : ℍ) * partialDeriv3 1 q x +
    (⟨0, 0, 0, 1⟩ : ℍ) * partialDeriv3 2 q x

/-- Pointwise multiplication operator scaling the real part of a quaternion by `α`:
`q₀ + q⃗ ↦ α q₀ + q⃗`. -/
def quatScalarMulOp (α : ℝ) (q : ℍ) : ℍ :=
  ⟨α * q.re, q.imI, q.imJ, q.imK⟩

/-- The multiplication operator `M` literally written in `Mathematics_Legatiuk.tex:361`:
`M(q₀ + q⃗) = ((m - 2) / (2(m - 1))) q₀ + q⃗` with `m = ν⁻¹`. -/
noncomputable def paperMulOp (ν : ℝ) (q : ℍ) : ℍ :=
  let m := ν⁻¹
  quatScalarMulOp ((m - 2) / (2 * (m - 1))) q

/-- The inverse multiplication operator `M⁻¹` required in `D M⁻¹ D u = 0` (Gürlebeck–Habetha–
Sprößig): `M⁻¹(q₀ + q⃗) = (2(m - 1) / (m - 2)) q₀ + q⃗` with `m = ν⁻¹`. -/
noncomputable def repairedMulOp (ν : ℝ) (q : ℍ) : ℍ :=
  let m := ν⁻¹
  quatScalarMulOp (2 * (m - 1) / (m - 2)) q

/-- `paperMulOp` and `repairedMulOp` are pointwise inverses when `m ≠ 1` and `m ≠ 2`. -/
theorem paperMulOp_repairedMulOp {ν : ℝ} (h1 : ν⁻¹ - 1 ≠ 0) (h2 : ν⁻¹ - 2 ≠ 0) (q : ℍ) :
    paperMulOp ν (repairedMulOp ν q) = q := by
  ext <;> simp [paperMulOp, repairedMulOp, quatScalarMulOp]
  field_simp [h1, h2]

/-- The paper's literal quaternionic equation `D (M (D u)) = 0` (`\label{elasticity_quaternionic}`,
lines 355–362) applied to a pure-vector displacement field `u`. -/
def SatisfiesPaperQuaternionicEquation (ν : ℝ) (u : Space3 → Fin 3 → ℝ) : Prop :=
  ∀ x : Space3, dirac3 (fun y ↦ paperMulOp ν (dirac3 (toPureQuat u) y)) x = 0

/-- The repaired quaternionic elasticity equation `D (M⁻¹ (D u)) = 0` applied to a pure-vector
displacement field `u`. -/
def SatisfiesQuaternionicEquation (ν : ℝ) (u : Space3 → Fin 3 → ℝ) : Prop :=
  ∀ x : Space3, dirac3 (fun y ↦ repairedMulOp ν (dirac3 (toPureQuat u) y)) x = 0

private noncomputable def reCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap
private noncomputable def imICLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap
private noncomputable def imJCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.imJₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap
private noncomputable def imKCLM : ℍ →L[ℝ] ℝ :=
  (QuaternionAlgebra.imKₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap

private theorem partialDeriv3_quat_re {q : Space3 → ℍ} (hq : ContDiff ℝ 1 q) (k : Fin 3)
    (x : Space3) :
    (partialDeriv3 k q x).re = partialDeriv3 k (fun y ↦ (q y).re) x := by
  have h := reCLM.coordinateDeriv_comp_left [k] (by simpa using hq) x
  have hfn : (reCLM ∘ q) = fun y ↦ (q y).re := rfl
  rw [hfn] at h
  exact h.symm

private theorem partialDeriv3_quat_imI {q : Space3 → ℍ} (hq : ContDiff ℝ 1 q) (k : Fin 3)
    (x : Space3) :
    (partialDeriv3 k q x).imI = partialDeriv3 k (fun y ↦ (q y).imI) x := by
  have h := imICLM.coordinateDeriv_comp_left [k] (by simpa using hq) x
  have hfn : (imICLM ∘ q) = fun y ↦ (q y).imI := rfl
  rw [hfn] at h
  exact h.symm

private theorem partialDeriv3_quat_imJ {q : Space3 → ℍ} (hq : ContDiff ℝ 1 q) (k : Fin 3)
    (x : Space3) :
    (partialDeriv3 k q x).imJ = partialDeriv3 k (fun y ↦ (q y).imJ) x := by
  have h := imJCLM.coordinateDeriv_comp_left [k] (by simpa using hq) x
  have hfn : (imJCLM ∘ q) = fun y ↦ (q y).imJ := rfl
  rw [hfn] at h
  exact h.symm

private theorem partialDeriv3_quat_imK {q : Space3 → ℍ} (hq : ContDiff ℝ 1 q) (k : Fin 3)
    (x : Space3) :
    (partialDeriv3 k q x).imK = partialDeriv3 k (fun y ↦ (q y).imK) x := by
  have h := imKCLM.coordinateDeriv_comp_left [k] (by simpa using hq) x
  have hfn : (imKCLM ∘ q) = fun y ↦ (q y).imK := rfl
  rw [hfn] at h
  exact h.symm

private theorem contDiff_mkQuat {n : ℕ} {a b c d : Space3 → ℝ}
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) (hd : ContDiff ℝ n d) :
    ContDiff ℝ n (fun y ↦ (⟨a y, b y, c y, d y⟩ : ℍ)) := by
  let L : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℍ :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl }
  exact L.toContinuousLinearMap.contDiff.comp (ha.prodMk (hb.prodMk (hc.prodMk hd)))

private theorem contDiff_toPureQuat {u : Space3 → Fin 3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (toPureQuat u) :=
  contDiff_mkQuat contDiff_const (contDiff_coord hu 0) (contDiff_coord hu 1) (contDiff_coord hu 2)

private theorem contDiff_quatScalarMulOp (α : ℝ) {q : Space3 → ℍ} (hq : ContDiff ℝ 1 q) :
    ContDiff ℝ 1 (fun y ↦ quatScalarMulOp α (q y)) := by
  let L : ℍ →ₗ[ℝ] ℍ :=
    { toFun := quatScalarMulOp α
      map_add' := fun _ _ ↦ by ext <;> simp [quatScalarMulOp, mul_add]
      map_smul' := fun r _ ↦ by ext <;> simp [quatScalarMulOp]; ring }
  exact L.toContinuousLinearMap.contDiff.comp hq

private theorem contDiff_dirac3 {q : Space3 → ℍ} (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (dirac3 q) := by
  have h0 : ContDiff ℝ 1 (partialDeriv3 0 q) := hq.coordinateDeriv_of_le [0] (by norm_num)
  have h1 : ContDiff ℝ 1 (partialDeriv3 1 q) := hq.coordinateDeriv_of_le [1] (by norm_num)
  have h2 : ContDiff ℝ 1 (partialDeriv3 2 q) := hq.coordinateDeriv_of_le [2] (by norm_num)
  exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).add (contDiff_const.mul h2)

private theorem partialDeriv3_zero_fn (k : Fin 3) (x : Space3) :
    partialDeriv3 k (fun _ : Space3 ↦ (0 : ℝ)) x = 0 := by
  exact congrFun (coordinateDeriv_const (n := 3) (0 : ℝ) (α := [k]) (by simp)) x

/-- Exact component formula for `D (M_α (D (toPureQuat u)))` on any `C²` 3D displacement field `u`,
where `M_α(q₀ + q⃗) = α q₀ + q⃗`:
- real part is `0`,
- `i`-th vector component is `-Δu_i + (1 - α) ∂_i (div u)`. -/
theorem dirac3_quatScalarMulOp_dirac3_components (α : ℝ) {u : Space3 → Fin 3 → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Space3) :
    let w := dirac3 (fun y ↦ quatScalarMulOp α (dirac3 (toPureQuat u) y)) x
    w.re = 0 ∧
      w.imI = -laplacian3 u x 0 + (1 - α) * grad3 (div3 u) x 0 ∧
      w.imJ = -laplacian3 u x 1 + (1 - α) * grad3 (div3 u) x 1 ∧
      w.imK = -laplacian3 u x 2 + (1 - α) * grad3 (div3 u) x 2 := by
  have hq : ContDiff ℝ 2 (toPureQuat u) := contDiff_toPureQuat hu
  have hq1 : ContDiff ℝ 1 (toPureQuat u) := hq.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 (dirac3 (toPureQuat u)) := contDiff_dirac3 hq
  have hMD1 : ContDiff ℝ 1 (fun y ↦ quatScalarMulOp α (dirac3 (toPureQuat u) y)) :=
    contDiff_quatScalarMulOp α hD1
  have hc0 : ContDiff ℝ 2 (fun y ↦ u y 0) := contDiff_coord hu 0
  have hc1 : ContDiff ℝ 2 (fun y ↦ u y 1) := contDiff_coord hu 1
  have hc2 : ContDiff ℝ 2 (fun y ↦ u y 2) := contDiff_coord hu 2
  have hp : ∀ j k : Fin 3, ContDiff ℝ 1 (partialDeriv3 j (fun y ↦ u y k)) :=
    fun j k ↦ contDiff_partialDeriv3 (contDiff_coord hu k) j
  have hD_re : (fun y ↦ (dirac3 (toPureQuat u) y).re) =
      fun y ↦ -(partialDeriv3 0 (fun z ↦ u z 0) y + partialDeriv3 1 (fun z ↦ u z 1) y +
        partialDeriv3 2 (fun z ↦ u z 2) y) := by
    ext y
    simp only [dirac3, Quaternion.re_add, Quaternion.re_mul,
      partialDeriv3_quat_imI hq1, partialDeriv3_quat_imJ hq1, partialDeriv3_quat_imK hq1]
    have h0 : (fun z ↦ (toPureQuat u z).imI) = fun z ↦ u z 0 := rfl
    have h1 : (fun z ↦ (toPureQuat u z).imJ) = fun z ↦ u z 1 := rfl
    have h2 : (fun z ↦ (toPureQuat u z).imK) = fun z ↦ u z 2 := rfl
    rw [h0, h1, h2]
    ring
  have hD_imI : (fun y ↦ (dirac3 (toPureQuat u) y).imI) =
      fun y ↦ partialDeriv3 1 (fun z ↦ u z 2) y + (-1 : ℝ) * partialDeriv3 2 (fun z ↦ u z 1) y := by
    ext y
    simp only [dirac3, Quaternion.imI_add, Quaternion.imI_mul,
      partialDeriv3_quat_re hq1, partialDeriv3_quat_imJ hq1, partialDeriv3_quat_imK hq1]
    have hr : (fun z ↦ (toPureQuat u z).re) = fun _ ↦ 0 := rfl
    have h1 : (fun z ↦ (toPureQuat u z).imJ) = fun z ↦ u z 1 := rfl
    have h2 : (fun z ↦ (toPureQuat u z).imK) = fun z ↦ u z 2 := rfl
    rw [hr, h1, h2, partialDeriv3_zero_fn 0 y]
    ring
  have hD_imJ : (fun y ↦ (dirac3 (toPureQuat u) y).imJ) =
      fun y ↦ partialDeriv3 2 (fun z ↦ u z 0) y + (-1 : ℝ) * partialDeriv3 0 (fun z ↦ u z 2) y := by
    ext y
    simp only [dirac3, Quaternion.imJ_add, Quaternion.imJ_mul,
      partialDeriv3_quat_re hq1, partialDeriv3_quat_imI hq1, partialDeriv3_quat_imK hq1]
    have hr : (fun z ↦ (toPureQuat u z).re) = fun _ ↦ 0 := rfl
    have h0 : (fun z ↦ (toPureQuat u z).imI) = fun z ↦ u z 0 := rfl
    have h2 : (fun z ↦ (toPureQuat u z).imK) = fun z ↦ u z 2 := rfl
    rw [hr, h0, h2, partialDeriv3_zero_fn 1 y]
    ring
  have hD_imK : (fun y ↦ (dirac3 (toPureQuat u) y).imK) =
      fun y ↦ partialDeriv3 0 (fun z ↦ u z 1) y + (-1 : ℝ) * partialDeriv3 1 (fun z ↦ u z 0) y := by
    ext y
    simp only [dirac3, Quaternion.imK_add, Quaternion.imK_mul,
      partialDeriv3_quat_re hq1, partialDeriv3_quat_imI hq1, partialDeriv3_quat_imJ hq1]
    have hr : (fun z ↦ (toPureQuat u z).re) = fun _ ↦ 0 := rfl
    have h0 : (fun z ↦ (toPureQuat u z).imI) = fun z ↦ u z 0 := rfl
    have h1 : (fun z ↦ (toPureQuat u z).imJ) = fun z ↦ u z 1 := rfl
    rw [hr, h0, h1, partialDeriv3_zero_fn 2 y]
    ring
  have hM_re : (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).re) =
      fun y ↦ (-α) * (partialDeriv3 0 (fun z ↦ u z 0) y + partialDeriv3 1 (fun z ↦ u z 1) y +
        partialDeriv3 2 (fun z ↦ u z 2) y) := by
    ext y
    have hr : (quatScalarMulOp α (dirac3 (toPureQuat u) y)).re =
        α * (dirac3 (toPureQuat u) y).re := rfl
    rw [hr, congrFun hD_re y]
    ring
  have hM_imI : (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).imI) =
      fun y ↦ partialDeriv3 1 (fun z ↦ u z 2) y + (-1 : ℝ) * partialDeriv3 2 (fun z ↦ u z 1) y :=
    hD_imI
  have hM_imJ : (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).imJ) =
      fun y ↦ partialDeriv3 2 (fun z ↦ u z 0) y + (-1 : ℝ) * partialDeriv3 0 (fun z ↦ u z 2) y :=
    hD_imJ
  have hM_imK : (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).imK) =
      fun y ↦ partialDeriv3 0 (fun z ↦ u z 1) y + (-1 : ℝ) * partialDeriv3 1 (fun z ↦ u z 0) y :=
    hD_imK
  have hdiv_eq : div3 u = fun y ↦ partialDeriv3 0 (fun z ↦ u z 0) y +
      partialDeriv3 1 (fun z ↦ u z 1) y + partialDeriv3 2 (fun z ↦ u z 2) y := by
    ext y; simp [div3, Fin.sum_univ_three]
  have hd_re : ∀ k : Fin 3,
      partialDeriv3 k (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).re) x =
        (-α) * grad3 (div3 u) x k := by
    intro k
    have hfun : (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).re) =
        fun y ↦ (-α) * div3 u y := by
      rw [hM_re, hdiv_eq]
    rw [hfun, partialDeriv3_const_mul (-α)]
    rfl
  have hd_grad : ∀ k : Fin 3,
      grad3 (div3 u) x k =
        partialDeriv3₂ k 0 (fun z ↦ u z 0) x + partialDeriv3₂ k 1 (fun z ↦ u z 1) x +
          partialDeriv3₂ k 2 (fun z ↦ u z 2) x := by
    intro k
    unfold grad3
    rw [hdiv_eq, partialDeriv3_add ((hp 0 0).add (hp 1 1)) (hp 2 2),
      partialDeriv3_add (hp 0 0) (hp 1 1)]
    simp_rw [partialDeriv3_comp]
  have hd_imI : ∀ k : Fin 3,
      partialDeriv3 k (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).imI) x =
        partialDeriv3₂ k 1 (fun z ↦ u z 2) x - partialDeriv3₂ k 2 (fun z ↦ u z 1) x := by
    intro k
    have hmul : ContDiff ℝ 1 (fun y ↦ (-1 : ℝ) * partialDeriv3 2 (fun z ↦ u z 1) y) := by
      simpa [smul_eq_mul] using (hp 2 1).const_smul (-1 : ℝ)
    rw [hM_imI, partialDeriv3_add (hp 1 2) hmul, partialDeriv3_const_mul (-1 : ℝ)]
    simp only [partialDeriv3_comp]; ring
  have hd_imJ : ∀ k : Fin 3,
      partialDeriv3 k (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).imJ) x =
        partialDeriv3₂ k 2 (fun z ↦ u z 0) x - partialDeriv3₂ k 0 (fun z ↦ u z 2) x := by
    intro k
    have hmul : ContDiff ℝ 1 (fun y ↦ (-1 : ℝ) * partialDeriv3 0 (fun z ↦ u z 2) y) := by
      simpa [smul_eq_mul] using (hp 0 2).const_smul (-1 : ℝ)
    rw [hM_imJ, partialDeriv3_add (hp 2 0) hmul, partialDeriv3_const_mul (-1 : ℝ)]
    simp only [partialDeriv3_comp]; ring
  have hd_imK : ∀ k : Fin 3,
      partialDeriv3 k (fun y ↦ (quatScalarMulOp α (dirac3 (toPureQuat u) y)).imK) x =
        partialDeriv3₂ k 0 (fun z ↦ u z 1) x - partialDeriv3₂ k 1 (fun z ↦ u z 0) x := by
    intro k
    have hmul : ContDiff ℝ 1 (fun y ↦ (-1 : ℝ) * partialDeriv3 1 (fun z ↦ u z 0) y) := by
      simpa [smul_eq_mul] using (hp 1 0).const_smul (-1 : ℝ)
    rw [hM_imK, partialDeriv3_add (hp 0 1) hmul, partialDeriv3_const_mul (-1 : ℝ)]
    simp only [partialDeriv3_comp]; ring
  have hs01 : partialDeriv3₂ 0 1 (fun z ↦ u z 2) x = partialDeriv3₂ 1 0 (fun z ↦ u z 2) x :=
    partialDeriv3₂_comm hc2 0 1 x
  have hs02 : partialDeriv3₂ 0 2 (fun z ↦ u z 1) x = partialDeriv3₂ 2 0 (fun z ↦ u z 1) x :=
    partialDeriv3₂_comm hc1 0 2 x
  have hs12 : partialDeriv3₂ 1 2 (fun z ↦ u z 0) x = partialDeriv3₂ 2 1 (fun z ↦ u z 0) x :=
    partialDeriv3₂_comm hc0 1 2 x
  have h10_1 : partialDeriv3₂ 1 0 (fun z ↦ u z 1) x = partialDeriv3₂ 0 1 (fun z ↦ u z 1) x :=
    partialDeriv3₂_comm hc1 1 0 x
  have h20_2 : partialDeriv3₂ 2 0 (fun z ↦ u z 2) x = partialDeriv3₂ 0 2 (fun z ↦ u z 2) x :=
    partialDeriv3₂_comm hc2 2 0 x
  have h01_0 : partialDeriv3₂ 0 1 (fun z ↦ u z 0) x = partialDeriv3₂ 1 0 (fun z ↦ u z 0) x :=
    partialDeriv3₂_comm hc0 0 1 x
  have h21_2 : partialDeriv3₂ 2 1 (fun z ↦ u z 2) x = partialDeriv3₂ 1 2 (fun z ↦ u z 2) x :=
    partialDeriv3₂_comm hc2 2 1 x
  have h02_0 : partialDeriv3₂ 0 2 (fun z ↦ u z 0) x = partialDeriv3₂ 2 0 (fun z ↦ u z 0) x :=
    partialDeriv3₂_comm hc0 0 2 x
  have h12_1 : partialDeriv3₂ 1 2 (fun z ↦ u z 1) x = partialDeriv3₂ 2 1 (fun z ↦ u z 1) x :=
    partialDeriv3₂_comm hc1 1 2 x
  let MD : Space3 → ℍ := fun y ↦ quatScalarMulOp α (dirac3 (toPureQuat u) y)
  have hMD1' : ContDiff ℝ 1 MD := hMD1
  have hr : ∀ k : Fin 3, (partialDeriv3 k MD x).re = (-α) * grad3 (div3 u) x k := fun k ↦ by
    rw [partialDeriv3_quat_re hMD1' k x]; exact hd_re k
  have hi : ∀ k : Fin 3, (partialDeriv3 k MD x).imI =
      partialDeriv3₂ k 1 (fun z ↦ u z 2) x - partialDeriv3₂ k 2 (fun z ↦ u z 1) x := fun k ↦ by
    rw [partialDeriv3_quat_imI hMD1' k x]; exact hd_imI k
  have hj : ∀ k : Fin 3, (partialDeriv3 k MD x).imJ =
      partialDeriv3₂ k 2 (fun z ↦ u z 0) x - partialDeriv3₂ k 0 (fun z ↦ u z 2) x := fun k ↦ by
    rw [partialDeriv3_quat_imJ hMD1' k x]; exact hd_imJ k
  have hk : ∀ k : Fin 3, (partialDeriv3 k MD x).imK =
      partialDeriv3₂ k 0 (fun z ↦ u z 1) x - partialDeriv3₂ k 1 (fun z ↦ u z 0) x := fun k ↦ by
    rw [partialDeriv3_quat_imK hMD1' k x]; exact hd_imK k
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (dirac3 MD x).re = 0
    simp only [dirac3, Quaternion.re_add, Quaternion.re_mul]
    rw [hi 0, hj 1, hk 2]
    linarith [hs01, hs02, hs12]
  · change (dirac3 MD x).imI = _
    simp only [dirac3, Quaternion.imI_add, Quaternion.imI_mul, laplacian3, Fin.sum_univ_three]
    rw [hr 0, hk 1, hj 2, hd_grad 0]
    linarith [h10_1, h20_2]
  · change (dirac3 MD x).imJ = _
    simp only [dirac3, Quaternion.imJ_add, Quaternion.imJ_mul, laplacian3, Fin.sum_univ_three]
    rw [hk 0, hr 1, hi 2, hd_grad 1]
    linarith [h01_0, h21_2]
  · change (dirac3 MD x).imK = _
    simp only [dirac3, Quaternion.imK_add, Quaternion.imK_mul, laplacian3, Fin.sum_univ_three]
    rw [hj 0, hi 1, hr 2, hd_grad 2]
    linarith [h02_0, h12_1]

/-- **Repaired Convertibility of Homogeneous Lamé and Quaternionic Formulations**
(repaired `\label{elasticity_quaternionic}`): for any `C²` displacement field `u`, with `μ ≠ 0`,
`ν ≠ 0`, `1 - 2ν ≠ 0`, and `λ = 2μν / (1 - 2ν)`, the homogeneous Lamé equation (`K = 0`) is
strictly equivalent to the repaired quaternionic equation `D M⁻¹ D u = 0`. -/
theorem satisfiesQuaternionicEquation_iff_satisfiesLameEquation
    {μ ν lam ρ : ℝ} (hμ : μ ≠ 0) (hν0 : ν ≠ 0) (hν : 1 - 2 * ν ≠ 0)
    (hlam : lam = 2 * μ * ν / (1 - 2 * ν))
    {u : Space3 → Fin 3 → ℝ} (hu : ContDiff ℝ 2 u) :
    SatisfiesQuaternionicEquation ν u ↔ SatisfiesLameEquation μ lam ρ (fun _ _ ↦ 0) u := by
  have hm2 : ν⁻¹ - 2 ≠ 0 := by
    intro h
    have : 1 - 2 * ν = 0 := by
      have := congrArg (· * ν) h
      field_simp [hν0] at this
      linarith
    exact hν this
  have hcoeff : 1 - 2 * (ν⁻¹ - 1) / (ν⁻¹ - 2) = -((lam + μ) / μ) := by
    rw [hlam]
    field_simp [hμ, hν0, hν, hm2]
    ring
  unfold SatisfiesQuaternionicEquation SatisfiesLameEquation
  constructor
  · intro h x i
    have hcomp := dirac3_quatScalarMulOp_dirac3_components (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2)) hu x
    have hx : dirac3 (fun y ↦ quatScalarMulOp (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2))
        (dirac3 (toPureQuat u) y)) x = 0 := h x
    fin_cases i
    · have hi : (dirac3 (fun y ↦ quatScalarMulOp (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2))
          (dirac3 (toPureQuat u) y)) x).imI = 0 := by rw [hx]; rfl
      rw [hcomp.2.1, hcoeff] at hi
      change μ * laplacian3 u x 0 + (lam + μ) * grad3 (div3 u) x 0 + ρ * 0 = 0
      have hmul := congrArg (· * (-μ)) hi
      field_simp [hμ] at hmul
      linarith
    · have hj : (dirac3 (fun y ↦ quatScalarMulOp (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2))
          (dirac3 (toPureQuat u) y)) x).imJ = 0 := by rw [hx]; rfl
      rw [hcomp.2.2.1, hcoeff] at hj
      change μ * laplacian3 u x 1 + (lam + μ) * grad3 (div3 u) x 1 + ρ * 0 = 0
      have hmul := congrArg (· * (-μ)) hj
      field_simp [hμ] at hmul
      linarith
    · have hk : (dirac3 (fun y ↦ quatScalarMulOp (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2))
          (dirac3 (toPureQuat u) y)) x).imK = 0 := by rw [hx]; rfl
      rw [hcomp.2.2.2, hcoeff] at hk
      change μ * laplacian3 u x 2 + (lam + μ) * grad3 (div3 u) x 2 + ρ * 0 = 0
      have hmul := congrArg (· * (-μ)) hk
      field_simp [hμ] at hmul
      linarith
  · intro h x
    have hcomp := dirac3_quatScalarMulOp_dirac3_components (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2)) hu x
    have h0 := h x 0
    have h1 := h x 1
    have h2 := h x 2
    simp only [mul_zero, add_zero] at h0 h1 h2
    change dirac3 (fun y ↦ quatScalarMulOp (2 * (ν⁻¹ - 1) / (ν⁻¹ - 2))
      (dirac3 (toPureQuat u) y)) x = 0
    ext
    · exact hcomp.1
    · rw [hcomp.2.1, hcoeff]
      have hd : μ * (-laplacian3 u x 0 + -((lam + μ) / μ) * grad3 (div3 u) x 0) = 0 := by
        field_simp [hμ]; linarith
      exact (mul_eq_zero.mp hd).resolve_left hμ
    · rw [hcomp.2.2.1, hcoeff]
      have hd : μ * (-laplacian3 u x 1 + -((lam + μ) / μ) * grad3 (div3 u) x 1) = 0 := by
        field_simp [hμ]; linarith
      exact (mul_eq_zero.mp hd).resolve_left hμ
    · rw [hcomp.2.2.2, hcoeff]
      have hd : μ * (-laplacian3 u x 2 + -((lam + μ) / μ) * grad3 (div3 u) x 2) = 0 := by
        field_simp [hμ]; linarith
      exact (mul_eq_zero.mp hd).resolve_left hμ

/-- Explicit smooth displacement field `u(x₁, x₂, x₃) = (x₁² - 3 x₂², 0, 0)` on `ℝ³` witnessing
that the literal `D M D u = 0` formulation in `Mathematics_Legatiuk.tex:355-362` (with
`M(q₀ + q⃗) = ((m - 2)/(2(m - 1))) q₀ + q⃗`) is not equivalent to the Lamé or tensor elasticity
equations at standard physical constants `μ = 1`, `ν = 1/4` (`λ = 1`, `m = 4`, `K = 0`). -/
def counterexampleDisplacement (x : Space3) : Fin 3 → ℝ :=
  ![(x 0) ^ 2 - 3 * (x 1) ^ 2, 0, 0]

private theorem contDiff_coord_eval (k : Fin 3) :
    ContDiff ℝ 2 (fun x : Space3 ↦ x k) :=
  (EuclideanSpace.proj k : Space3 →L[ℝ] ℝ).contDiff

/-- Smoothness (`C²`) of `counterexampleDisplacement`. -/
theorem contDiff_counterexampleDisplacement : ContDiff ℝ 2 counterexampleDisplacement := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact ((contDiff_coord_eval 0).pow 2).sub (contDiff_const.mul ((contDiff_coord_eval 1).pow 2))
  · exact contDiff_const
  · exact contDiff_const

private theorem euclidean_single_apply (k j : Fin 3) :
    (EuclideanSpace.single k (1 : ℝ)) j = if k = j then 1 else 0 := by
  simp [EuclideanSpace.single, eq_comm]

private theorem partialDeriv3_coord_eval (k j : Fin 3) (x : Space3) :
    partialDeriv3 k (fun y : Space3 ↦ y j) x = if k = j then 1 else 0 := by
  have hL : HasFDerivAt (fun y : Space3 ↦ y j) (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt
  rw [partialDeriv3, coordinateDeriv_cons, coordinateDeriv_nil, hL.fderiv]
  exact euclidean_single_apply k j

private theorem partialDeriv3_sq_coord (k j : Fin 3) (x : Space3) :
    partialDeriv3 k (fun y : Space3 ↦ (y j) ^ 2) x = if k = j then 2 * x j else 0 := by
  have h1 : HasFDerivAt (fun y : Space3 ↦ y j) (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun y : Space3 ↦ y j * y j)
      ((x j) • (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) +
        (x j) • (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ)) x :=
    h1.mul h1
  have hfun : (fun y : Space3 ↦ (y j) ^ 2) = fun y : Space3 ↦ y j * y j := by
    ext y; ring
  rw [hfun, partialDeriv3, coordinateDeriv_cons, coordinateDeriv_nil, hsq.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change x j * (EuclideanSpace.single k (1 : ℝ)) j + x j * (EuclideanSpace.single k (1 : ℝ)) j = _
  rw [euclidean_single_apply k j]
  by_cases hkj : k = j
  · simp [hkj]; ring
  · simp [hkj]

private theorem div3_counterexample (x : Space3) :
    div3 counterexampleDisplacement x = 2 * x 0 := by
  have hsub : partialDeriv3 0 (fun y : Space3 ↦ (y 0) ^ 2 - 3 * (y 1) ^ 2) x = 2 * x 0 := by
    have ha : ContDiff ℝ 1 (fun y : Space3 ↦ (y 0) ^ 2) :=
      ((contDiff_coord_eval 0).pow 2).of_le (by norm_num)
    have hb : ContDiff ℝ 1 (fun y : Space3 ↦ (y 1) ^ 2) :=
      ((contDiff_coord_eval 1).pow 2).of_le (by norm_num)
    have hfun : (fun y : Space3 ↦ (y 0) ^ 2 - 3 * (y 1) ^ 2) =
        fun y : Space3 ↦ (y 0) ^ 2 + (-3 : ℝ) * (y 1) ^ 2 := by ext y; ring
    have hmul : ContDiff ℝ 1 (fun y : Space3 ↦ (-3 : ℝ) * (y 1) ^ 2) := by
      simpa [smul_eq_mul] using hb.const_smul (-3 : ℝ)
    rw [hfun, partialDeriv3_add ha hmul, partialDeriv3_const_mul (-3 : ℝ),
      partialDeriv3_sq_coord, partialDeriv3_sq_coord]
    norm_num
  simp [div3, Fin.sum_univ_three, counterexampleDisplacement, hsub, partialDeriv3_zero_fn]

private theorem grad3_div3_counterexample (x : Space3) :
    grad3 (div3 counterexampleDisplacement) x 0 = 2 ∧
    grad3 (div3 counterexampleDisplacement) x 1 = 0 ∧
    grad3 (div3 counterexampleDisplacement) x 2 = 0 := by
  have hfun : div3 counterexampleDisplacement = fun y : Space3 ↦ 2 * y 0 :=
    funext div3_counterexample
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [grad3, hfun, partialDeriv3_const_mul 2, partialDeriv3_coord_eval]

private theorem laplacian3_counterexample (x : Space3) :
    laplacian3 counterexampleDisplacement x 0 = -4 ∧
    laplacian3 counterexampleDisplacement x 1 = 0 ∧
    laplacian3 counterexampleDisplacement x 2 = 0 := by
  have ha : ContDiff ℝ 1 (fun y : Space3 ↦ (y 0) ^ 2) :=
    ((contDiff_coord_eval 0).pow 2).of_le (by norm_num)
  have hb : ContDiff ℝ 1 (fun y : Space3 ↦ (y 1) ^ 2) :=
    ((contDiff_coord_eval 1).pow 2).of_le (by norm_num)
  have hmul : ContDiff ℝ 1 (fun y : Space3 ↦ (-3 : ℝ) * (y 1) ^ 2) := by
    simpa [smul_eq_mul] using hb.const_smul (-3 : ℝ)
  have hp0 : partialDeriv3 0 (fun y : Space3 ↦ (y 0) ^ 2 - 3 * (y 1) ^ 2) =
      fun y : Space3 ↦ 2 * y 0 := by
    ext y
    have hfun : (fun z : Space3 ↦ (z 0) ^ 2 - 3 * (z 1) ^ 2) =
        fun z : Space3 ↦ (z 0) ^ 2 + (-3 : ℝ) * (z 1) ^ 2 := by ext z; ring
    rw [hfun, partialDeriv3_add ha hmul, partialDeriv3_const_mul (-3 : ℝ),
      partialDeriv3_sq_coord, partialDeriv3_sq_coord]
    norm_num
  have hp1 : partialDeriv3 1 (fun y : Space3 ↦ (y 0) ^ 2 - 3 * (y 1) ^ 2) =
      fun y : Space3 ↦ (-6 : ℝ) * y 1 := by
    ext y
    have hfun : (fun z : Space3 ↦ (z 0) ^ 2 - 3 * (z 1) ^ 2) =
        fun z : Space3 ↦ (z 0) ^ 2 + (-3 : ℝ) * (z 1) ^ 2 := by ext z; ring
    rw [hfun, partialDeriv3_add ha hmul, partialDeriv3_const_mul (-3 : ℝ),
      partialDeriv3_sq_coord, partialDeriv3_sq_coord]
    simp; ring
  have hp2 : partialDeriv3 2 (fun y : Space3 ↦ (y 0) ^ 2 - 3 * (y 1) ^ 2) =
      fun _ : Space3 ↦ (0 : ℝ) := by
    ext y
    have hfun : (fun z : Space3 ↦ (z 0) ^ 2 - 3 * (z 1) ^ 2) =
        fun z : Space3 ↦ (z 0) ^ 2 + (-3 : ℝ) * (z 1) ^ 2 := by ext z; ring
    rw [hfun, partialDeriv3_add ha hmul, partialDeriv3_const_mul (-3 : ℝ),
      partialDeriv3_sq_coord, partialDeriv3_sq_coord]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [laplacian3, Fin.sum_univ_three, counterexampleDisplacement,
      Matrix.cons_val_zero, ← partialDeriv3_comp, hp0, hp1, hp2,
      partialDeriv3_const_mul 2, partialDeriv3_const_mul (-6 : ℝ),
      partialDeriv3_coord_eval, partialDeriv3_zero_fn]
    norm_num
  · simp only [laplacian3, Fin.sum_univ_three, counterexampleDisplacement,
      Matrix.cons_val_one, Matrix.cons_val_zero, ← partialDeriv3_comp]
    have h0 : partialDeriv3 0 (fun _ : Space3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (partialDeriv3_zero_fn 0)
    have h1 : partialDeriv3 1 (fun _ : Space3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (partialDeriv3_zero_fn 1)
    have h2 : partialDeriv3 2 (fun _ : Space3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (partialDeriv3_zero_fn 2)
    change partialDeriv3 0 (partialDeriv3 0 (fun _ ↦ (0 : ℝ))) x +
      partialDeriv3 1 (partialDeriv3 1 (fun _ ↦ (0 : ℝ))) x +
      partialDeriv3 2 (partialDeriv3 2 (fun _ ↦ (0 : ℝ))) x = 0
    rw [h0, h1, h2, partialDeriv3_zero_fn, partialDeriv3_zero_fn, partialDeriv3_zero_fn]
    ring
  · simp only [laplacian3, Fin.sum_univ_three, counterexampleDisplacement,
      Matrix.cons_val_two, ← partialDeriv3_comp]
    have h0 : partialDeriv3 0 (fun _ : Space3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (partialDeriv3_zero_fn 0)
    have h1 : partialDeriv3 1 (fun _ : Space3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (partialDeriv3_zero_fn 1)
    have h2 : partialDeriv3 2 (fun _ : Space3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext (partialDeriv3_zero_fn 2)
    change partialDeriv3 0 (partialDeriv3 0 (fun _ ↦ (0 : ℝ))) x +
      partialDeriv3 1 (partialDeriv3 1 (fun _ ↦ (0 : ℝ))) x +
      partialDeriv3 2 (partialDeriv3 2 (fun _ ↦ (0 : ℝ))) x = 0
    rw [h0, h1, h2, partialDeriv3_zero_fn, partialDeriv3_zero_fn, partialDeriv3_zero_fn]
    ring

/-- **Counterexample to the literal `D M D u = 0` formula** (`Mathematics_Legatiuk.tex:355-362`):
at physically valid isotropic parameters `μ = 1`, `ν = 1/4`, `λ = 1`, `ρ = 1`, `K = 0`, the smooth
displacement field `u(x₁, x₂, x₃) = (x₁² - 3 x₂², 0, 0)` satisfies the tensor system (`B₁`), the
Lamé equation (`B₂`), and the repaired quaternionic equation `D M⁻¹ D u = 0`, yet violates the
paper's literal equation `D M D u = 0` (whose `i`-component equals `16 / 3 ≠ 0`). -/
theorem paperQuaternionic_counterexample :
    SatisfiesTensorSystem 1 (1 / 4) 1 (fun _ _ ↦ 0) counterexampleDisplacement ∧
    SatisfiesLameEquation 1 1 1 (fun _ _ ↦ 0) counterexampleDisplacement ∧
    SatisfiesQuaternionicEquation (1 / 4) counterexampleDisplacement ∧
    ¬ SatisfiesPaperQuaternionicEquation (1 / 4) counterexampleDisplacement := by
  have hLame : SatisfiesLameEquation 1 1 1 (fun _ _ ↦ 0) counterexampleDisplacement := by
    intro x i
    obtain ⟨hg0, hg1, hg2⟩ := grad3_div3_counterexample x
    obtain ⟨hl0, hl1, hl2⟩ := laplacian3_counterexample x
    fin_cases i
    · change 1 * laplacian3 counterexampleDisplacement x 0 +
        (1 + 1) * grad3 (div3 counterexampleDisplacement) x 0 + 1 * 0 = 0
      rw [hl0, hg0]; norm_num
    · change 1 * laplacian3 counterexampleDisplacement x 1 +
        (1 + 1) * grad3 (div3 counterexampleDisplacement) x 1 + 1 * 0 = 0
      rw [hl1, hg1]; norm_num
    · change 1 * laplacian3 counterexampleDisplacement x 2 +
        (1 + 1) * grad3 (div3 counterexampleDisplacement) x 2 + 1 * 0 = 0
      rw [hl2, hg2]; norm_num
  have hTensor : SatisfiesTensorSystem 1 (1 / 4) 1 (fun _ _ ↦ 0) counterexampleDisplacement :=
    (satisfiesTensorSystem_iff_satisfiesLameEquation (by norm_num) (by norm_num)
      contDiff_counterexampleDisplacement).mpr hLame
  have hRepaired : SatisfiesQuaternionicEquation (1 / 4) counterexampleDisplacement :=
    (satisfiesQuaternionicEquation_iff_satisfiesLameEquation (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) contDiff_counterexampleDisplacement).mpr hLame
  have hNotPaper : ¬ SatisfiesPaperQuaternionicEquation (1 / 4) counterexampleDisplacement := by
    intro h
    have hx := h 0
    have hcomp := dirac3_quatScalarMulOp_dirac3_components
      (((1 / 4 : ℝ)⁻¹ - 2) / (2 * ((1 / 4 : ℝ)⁻¹ - 1))) contDiff_counterexampleDisplacement 0
    have hi : (dirac3 (fun y ↦ paperMulOp (1 / 4)
        (dirac3 (toPureQuat counterexampleDisplacement) y)) 0).imI = 0 := by
      rw [hx]; rfl
    change (dirac3 (fun y ↦ quatScalarMulOp (((1 / 4 : ℝ)⁻¹ - 2) / (2 * ((1 / 4 : ℝ)⁻¹ - 1)))
      (dirac3 (toPureQuat counterexampleDisplacement) y)) 0).imI = 0 at hi
    rw [hcomp.2.1, (laplacian3_counterexample 0).1, (grad3_div3_counterexample 0).1] at hi
    norm_num at hi
  exact ⟨hTensor, hLame, hRepaired, hNotPaper⟩

/-! ### 4. Categorical Convertibility Diagram for Linear Elasticity -/

/-- The single assumption set `Set_{A₁}` of 3D homogeneous static isotropic linear elasticity
(indexed by `Fin 1`), acting in physical dimension `3`. -/
def elasticityModelCategory (μ ν _lam ρ : ℝ) :
    ModelCategory (Fin 1) (Set (Space3 → Fin 3 → ℝ)) where
  dimension := 3
  objs := { ⟨{0}, by simp⟩ }
  formalization _ := { u | ContDiff ℝ 2 u ∧ SatisfiesTensorSystem μ ν ρ (fun _ _ ↦ 0) u }

/-- The unique assumption-set object of `elasticityModelCategory`. -/
def elasticityObj (μ ν lam ρ : ℝ) : (elasticityModelCategory μ ν lam ρ).Obj :=
  ⟨⟨{0}, by simp⟩, by simp [elasticityModelCategory]⟩

/-- The solution-set functor sending `Set_{A₁}` to the `C²` solution set of the tensor elasticity
system `B₁` (viewed as an object in `Type`, where morphisms are functions). -/
def tensorFunctor (μ ν lam ρ : ℝ) :
    CategoryTheory.Functor (elasticityModelCategory μ ν lam ρ).Obj Type where
  obj _ :=
    { u : Space3 → Fin 3 → ℝ // ContDiff ℝ 2 u ∧ SatisfiesTensorSystem μ ν ρ (fun _ _ ↦ 0) u }
  map _ := TypeCat.ofHom id

/-- The solution-set functor sending `Set_{A₁}` to the `C²` solution set of the Lamé equation `B₂`.
-/
def lameFunctor (μ ν lam ρ : ℝ) :
    CategoryTheory.Functor (elasticityModelCategory μ ν lam ρ).Obj Type where
  obj _ :=
    { u : Space3 → Fin 3 → ℝ // ContDiff ℝ 2 u ∧ SatisfiesLameEquation μ lam ρ (fun _ _ ↦ 0) u }
  map _ := TypeCat.ofHom id

/-- The solution-set functor sending `Set_{A₁}` to the `C²` solution set of the repaired
quaternionic Dirac equation `B₃` (`D M⁻¹ D u = 0`). -/
def quaternionicFunctor (μ ν lam ρ : ℝ) :
    CategoryTheory.Functor (elasticityModelCategory μ ν lam ρ).Obj Type where
  obj _ := { u : Space3 → Fin 3 → ℝ // ContDiff ℝ 2 u ∧ SatisfiesQuaternionicEquation ν u }
  map _ := TypeCat.ofHom id

/-- **Categorical Convertibility of Linear Elasticity Formulations** (Section 4, lines 364–392):
under valid isotropic parameters (`μ ≠ 0`, `ν ≠ 0`, `1 - 2ν ≠ 0`, `λ = 2μν / (1 - 2ν)`), the
tensor system `B₁`, the Lamé equation `B₂`, and the repaired quaternionic equation `B₃` are
mutually convertible model formulations over `Set_{A₁}` via explicit natural isomorphisms of
`C²` solution-set functors. -/
theorem elasticity_mutuallyConvertible {μ ν lam ρ : ℝ} (hμ : μ ≠ 0) (hν0 : ν ≠ 0)
    (hν : 1 - 2 * ν ≠ 0) (hlam : lam = 2 * μ * ν / (1 - 2 * ν)) :
    ModelCategory.MutuallyConvertibleFormulations
      (tensorFunctor μ ν lam ρ) (lameFunctor μ ν lam ρ) (elasticityObj μ ν lam ρ)
      ((tensorFunctor μ ν lam ρ).obj (elasticityObj μ ν lam ρ))
      ((lameFunctor μ ν lam ρ).obj (elasticityObj μ ν lam ρ)) ∧
    ModelCategory.MutuallyConvertibleFormulations
      (lameFunctor μ ν lam ρ) (quaternionicFunctor μ ν lam ρ) (elasticityObj μ ν lam ρ)
      ((lameFunctor μ ν lam ρ).obj (elasticityObj μ ν lam ρ))
      ((quaternionicFunctor μ ν lam ρ).obj (elasticityObj μ ν lam ρ)) := by
  let e12 : tensorFunctor μ ν lam ρ ≅ lameFunctor μ ν lam ρ :=
    CategoryTheory.NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun ⟨u, hu, hT⟩ ↦
            ⟨u, hu, (satisfiesTensorSystem_iff_satisfiesLameEquation hν hlam hu).mp hT⟩
          invFun := fun ⟨u, hu, hL⟩ ↦
            ⟨u, hu, (satisfiesTensorSystem_iff_satisfiesLameEquation hν hlam hu).mpr hL⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl)
  let e23 : lameFunctor μ ν lam ρ ≅ quaternionicFunctor μ ν lam ρ :=
    CategoryTheory.NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun ⟨u, hu, hL⟩ ↦
            ⟨u, hu, (satisfiesQuaternionicEquation_iff_satisfiesLameEquation
              hμ hν0 hν hlam hu).mpr hL⟩
          invFun := fun ⟨u, hu, hQ⟩ ↦
            ⟨u, hu, (satisfiesQuaternionicEquation_iff_satisfiesLameEquation
              hμ hν0 hν hlam hu).mp hQ⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl)
  exact ⟨⟨rfl, rfl, ⟨e12⟩⟩, ⟨rfl, rfl, ⟨e23⟩⟩⟩

end Elasticity

end Papers.arxiv_2108_06288
