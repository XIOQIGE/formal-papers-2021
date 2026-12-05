module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Euclidean Space-Time, Paraboloid Polynomial, and Heat Operator

This module defines the Euclidean space-time carrier $\mathbb{R}^{N+1} = \mathbb{R}^N \times
\mathbb{R}$, the paraboloid polynomial $w(x, t) = t - |x|^2$, and the classical heat operator
$H = \Delta_x - \partial_t$, together with its linearity, translation invariance, Leibniz product
rule, and regularity properties (`arXiv:2106.10475v1`, Section 1 and Appendix A).

## Main declarations

* `Papers.arxiv_2106_10475.SpaceTime`: Euclidean space-time $\mathbb{R}^N \times \mathbb{R}$
  with points $z = (x, t)$, where $x \in \mathbb{R}^N$ carries the Euclidean $L^2$ norm.
* `Papers.arxiv_2106_10475.caloricParaboloidPoly`: the paraboloid polynomial
  $w(x, t) = t - |x|^2$.
* `Papers.arxiv_2106_10475.heatOp`: the heat operator $H = \Delta_x - \partial_t$, together
  with linearity (`heatOp_add`, `heatOp_sub`, `heatOp_smul`, `heatOp_sum`), translation invariance
  (`heatOp_comp_add_left`, `heatOp_comp_add_right`, `heatOp_comp_sub_right`), action on $w$
  (`heatOp_caloricParaboloidPoly`), Leibniz rule (`heatOp_mul`), continuity (`continuousOn_heatOp`),
  and smoothness (`contDiff_heatOp`).

## Source correspondence

* Section 1 (`dirichlet.tex`, lines 104–109): space-time $z = (x, t)$, paraboloid polynomial
  $w(x, t) = t - |x|^2$, and heat operator $H = \Delta - \partial_t$.
* Section 2 (`dirichlet.tex`, line 181): left-translation invariance of $H$.
* Appendix A (`dirichlet.tex`, line 243): Leibniz product identity
  $H(\psi u) = u H\psi + \psi H u + 2 \langle \nabla_x u, \nabla_x \psi \rangle$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian Metric Set TauCeti Topology
open scoped ContDiff Gradient

/-! ### 1. Euclidean Space-Time and the Paraboloid Polynomial -/

/-- Euclidean space-time $\mathbb{R}^N \times \mathbb{R}$ with points $z = (x, t)$, where
$x \in \mathbb{R}^N$ carries the Euclidean $L^2$ norm and $t \in \mathbb{R}$ is time. -/
abbrev SpaceTime (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N) × ℝ

/-- The paraboloid polynomial $w(x, t) = t - |x|^2$ on $\mathbb{R}^N \times \mathbb{R}$. -/
def caloricParaboloidPoly (N : ℕ) (z : SpaceTime N) : ℝ :=
  z.2 - ‖z.1‖ ^ 2

/-- Function-level unfolding of `caloricParaboloidPoly`. -/
theorem caloricParaboloidPoly_def (N : ℕ) :
    caloricParaboloidPoly N = fun z ↦ z.2 - ‖z.1‖ ^ 2 := by
  ext z; rw [caloricParaboloidPoly]

@[simp, grind =]
theorem caloricParaboloidPoly_apply (N : ℕ) (z : SpaceTime N) :
    caloricParaboloidPoly N z = z.2 - ‖z.1‖ ^ 2 := by
  rw [caloricParaboloidPoly]

/-- At the space-time origin $0 = (0, 0)$, the paraboloid polynomial vanishes. -/
theorem caloricParaboloidPoly_zero (N : ℕ) :
    caloricParaboloidPoly N 0 = 0 := by
  simp

/-- The paraboloid polynomial $w(x, t) = t - |x|^2$ is smooth of class $C^\infty$ on
$\mathbb{R}^N \times \mathbb{R}$. -/
theorem contDiff_caloricParaboloidPoly (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (caloricParaboloidPoly N) := by
  rw [caloricParaboloidPoly_def]
  exact contDiff_snd.sub (contDiff_fst.norm_sq ℝ)

/-- Continuity of the paraboloid polynomial $w(x, t) = t - |x|^2$. -/
theorem continuous_caloricParaboloidPoly (N : ℕ) :
    Continuous (caloricParaboloidPoly N) :=
  (contDiff_caloricParaboloidPoly N).continuous

/-! ### 2. The Heat Operator $H = \Delta_x - \partial_t$ -/

/-- The classical heat operator $H u(x, t) = \Delta_x u(x, t) - \partial_t u(x, t)$ on
$\mathbb{R}^N \times \mathbb{R}$. -/
def heatOp {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) : ℝ :=
  Laplacian.laplacian (fun x ↦ u (x, z.2)) z.1 - deriv (fun t ↦ u (z.1, t)) z.2

/-- Pointwise unfolding of `heatOp` into the spatial Laplacian minus the time derivative. -/
theorem heatOp_def {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatOp u z =
      Laplacian.laplacian (fun x ↦ u (x, z.2)) z.1 - deriv (fun t ↦ u (z.1, t)) z.2 := by
  rw [heatOp]

@[simp]
theorem heatOp_const {N : ℕ} (c : ℝ) (z : SpaceTime N) :
    heatOp (fun _ : SpaceTime N ↦ c) z = 0 := by
  simp [heatOp]

@[simp]
theorem heatOp_zero {N : ℕ} (z : SpaceTime N) :
    heatOp (0 : SpaceTime N → ℝ) z = 0 :=
  heatOp_const 0 z

private theorem laplacian_const_mul_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : ℝ) (f : E → ℝ) (x : E) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · let l : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
    have hcomp : (fun y ↦ c * f y) = l ∘ f := by ext y; simp [l]
    rw [hcomp, congrFun (laplacian_CLE_comp_left (l := l)) x]
    simp [l]

/-- The heat operator commutes with negation. -/
theorem heatOp_neg {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatOp (-u) z = -heatOp u z := by
  rw [heatOp_def, heatOp_def]
  change Δ (-(fun x ↦ u (x, z.2))) z.1 - deriv (fun t ↦ -u (z.1, t)) z.2 = _
  rw [congrFun laplacian_neg z.1, Pi.neg_apply, deriv.fun_neg]
  ring

/-- Pointwise lambda form of `heatOp_neg`. -/
theorem heatOp_fun_neg {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatOp (fun w ↦ -u w) z = -heatOp u z :=
  heatOp_neg u z

/-- The heat operator commutes with left multiplication by a real constant. -/
theorem heatOp_const_mul {N : ℕ} (c : ℝ) (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatOp (fun w ↦ c * u w) z = c * heatOp u z := by
  simp only [heatOp_def, laplacian_const_mul_real, deriv_const_mul_field]
  ring

/-- The heat operator commutes with real scalar multiplication. -/
theorem heatOp_smul {N : ℕ} (c : ℝ) (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatOp (c • u) z = c • heatOp u z :=
  heatOp_const_mul c u z

private theorem contDiffAt_spatialSlice {N : ℕ} {k : WithTop ℕ∞} {u : SpaceTime N → ℝ}
    {z : SpaceTime N} (hu : ContDiffAt ℝ k u z) :
    ContDiffAt ℝ k (fun x ↦ u (x, z.2)) z.1 :=
  hu.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem contDiffAt_temporalSlice {N : ℕ} {k : WithTop ℕ∞} {u : SpaceTime N → ℝ}
    {z : SpaceTime N} (hu : ContDiffAt ℝ k u z) :
    ContDiffAt ℝ k (fun t ↦ u (z.1, t)) z.2 :=
  hu.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)

/-- Slicewise additivity of `heatOp` assuming spatial $C^2$ regularity and temporal
differentiability at $z$. -/
theorem heatOp_add_of_slices {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hux : ContDiffAt ℝ 2 (fun x ↦ u (x, z.2)) z.1)
    (hvx : ContDiffAt ℝ 2 (fun x ↦ v (x, z.2)) z.1)
    (hut : DifferentiableAt ℝ (fun t ↦ u (z.1, t)) z.2)
    (hvt : DifferentiableAt ℝ (fun t ↦ v (z.1, t)) z.2) :
    heatOp (u + v) z = heatOp u z + heatOp v z := by
  have hlap : Δ (fun x ↦ u (x, z.2) + v (x, z.2)) z.1 =
      Δ (fun x ↦ u (x, z.2)) z.1 + Δ (fun x ↦ v (x, z.2)) z.1 :=
    hux.laplacian_add hvx
  simp only [heatOp_def, Pi.add_apply, hlap, deriv_fun_add hut hvt]
  ring

/-- Additivity of the heat operator for functions of class $C^2$ at $z$. -/
theorem heatOp_add {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (u + v) z = heatOp u z + heatOp v z :=
  heatOp_add_of_slices (contDiffAt_spatialSlice hu) (contDiffAt_spatialSlice hv)
    ((contDiffAt_temporalSlice hu).differentiableAt (by norm_num))
    ((contDiffAt_temporalSlice hv).differentiableAt (by norm_num))

/-- Pointwise lambda form of `heatOp_add`. -/
theorem heatOp_fun_add {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (fun w ↦ u w + v w) z = heatOp u z + heatOp v z :=
  heatOp_add hu hv

/-- Slicewise linearity of `heatOp` under subtraction. -/
theorem heatOp_sub_of_slices {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hux : ContDiffAt ℝ 2 (fun x ↦ u (x, z.2)) z.1)
    (hvx : ContDiffAt ℝ 2 (fun x ↦ v (x, z.2)) z.1)
    (hut : DifferentiableAt ℝ (fun t ↦ u (z.1, t)) z.2)
    (hvt : DifferentiableAt ℝ (fun t ↦ v (z.1, t)) z.2) :
    heatOp (u - v) z = heatOp u z - heatOp v z := by
  have hlap : Δ (fun x ↦ u (x, z.2) - v (x, z.2)) z.1 =
      Δ (fun x ↦ u (x, z.2)) z.1 - Δ (fun x ↦ v (x, z.2)) z.1 :=
    hux.laplacian_sub hvx
  simp only [heatOp_def, Pi.sub_apply, hlap, deriv_fun_sub hut hvt]
  ring

/-- Linearity of the heat operator under subtraction for functions of class $C^2$ at $z$. -/
theorem heatOp_sub {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (u - v) z = heatOp u z - heatOp v z :=
  heatOp_sub_of_slices (contDiffAt_spatialSlice hu) (contDiffAt_spatialSlice hv)
    ((contDiffAt_temporalSlice hu).differentiableAt (by norm_num))
    ((contDiffAt_temporalSlice hv).differentiableAt (by norm_num))

/-- Pointwise lambda form of `heatOp_sub`. -/
theorem heatOp_fun_sub {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (fun w ↦ u w - v w) z = heatOp u z - heatOp v z :=
  heatOp_sub hu hv

/-- Finite-sum linearity of `heatOp` for families of functions of class $C^2$ at $z$. -/
theorem heatOp_sum {N : ℕ} {ι : Type*} (s : Finset ι) {f : ι → SpaceTime N → ℝ}
    {z : SpaceTime N} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    heatOp (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, heatOp (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun w ↦ ∑ i ∈ s, f i w) z :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [heatOp_fun_add hfa hfs, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Locality of the heat operator: if $u$ and $v$ agree in a neighborhood of $z$, then
$H u(z) = H v(z)$. -/
theorem heatOp_congr_nhds {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (h : u =ᶠ[𝓝 z] v) :
    heatOp u z = heatOp v z := by
  have hx : (fun x ↦ u (x, z.2)) =ᶠ[𝓝 z.1] (fun x ↦ v (x, z.2)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  have ht : (fun t ↦ u (z.1, t)) =ᶠ[𝓝 z.2] (fun t ↦ v (z.1, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h
  simp only [heatOp_def, (laplacian_congr_nhds hx).eq_of_nhds, ht.deriv_eq]

/-- Outside the topological support of $u$, the heat operator $H u$ vanishes. -/
theorem heatOp_eq_zero_of_notMem_tsupport {N : ℕ} {u : SpaceTime N → ℝ} {z : SpaceTime N}
    (hz : z ∉ tsupport u) :
    heatOp u z = 0 := by
  rw [heatOp_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hz), heatOp_zero]

/-- Left-translation invariance of the heat operator: $H(u(z_0 + \cdot))(z) = (H u)(z_0 + z)$. -/
theorem heatOp_comp_add_left {N : ℕ} (u : SpaceTime N → ℝ) (z₀ z : SpaceTime N) :
    heatOp (fun w ↦ u (z₀ + w)) z = heatOp u (z₀ + z) := by
  have hx : (fun x : EuclideanSpace ℝ (Fin N) ↦ u (z₀ + (x, z.2))) =
      fun x ↦ u (x + z₀.1, z₀.2 + z.2) :=
    funext fun x ↦ congrArg (fun a ↦ u (a, z₀.2 + z.2)) (add_comm z₀.1 x)
  have hlap := congrFun (TauCeti.laplacian_comp_add_right (fun x ↦ u (x, z₀.2 + z.2)) z₀.1) z.1
  have hder := deriv_comp_const_add (f := fun t ↦ u (z₀.1 + z.1, t)) z₀.2 z.2
  rw [heatOp_def, heatOp_def, hx, hlap]
  change Laplacian.laplacian (fun x ↦ u (x, z₀.2 + z.2)) (z.1 + z₀.1) -
      deriv (fun t ↦ u (z₀.1 + z.1, z₀.2 + t)) z.2 =
    Laplacian.laplacian (fun x ↦ u (x, z₀.2 + z.2)) (z₀.1 + z.1) -
      deriv (fun t ↦ u (z₀.1 + z.1, t)) (z₀.2 + z.2)
  rw [add_comm z.1 z₀.1, hder]

/-- Right-translation invariance of the heat operator: $H(u(\cdot + z_0))(z) = (H u)(z + z_0)$. -/
theorem heatOp_comp_add_right {N : ℕ} (u : SpaceTime N → ℝ) (z₀ z : SpaceTime N) :
    heatOp (fun w ↦ u (w + z₀)) z = heatOp u (z + z₀) := by
  simpa only [add_comm z₀] using heatOp_comp_add_left u z₀ z

/-- Translation invariance under subtracting a fixed point:
$H(u(\cdot - z_0))(z) = (H u)(z - z_0)$. -/
theorem heatOp_comp_sub_right {N : ℕ} (u : SpaceTime N → ℝ) (z₀ z : SpaceTime N) :
    heatOp (fun w ↦ u (w - z₀)) z = heatOp u (z - z₀) := by
  simpa only [sub_eq_add_neg] using heatOp_comp_add_right u (-z₀) z

/-- On a function depending only on the spatial coordinate, $H$ reduces to the spatial
Laplacian. -/
theorem heatOp_comp_fst {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) (z : SpaceTime N) :
    heatOp (fun w : SpaceTime N ↦ f w.1) z = Laplacian.laplacian f z.1 := by
  simp [heatOp_def]

/-- On a function depending only on the time coordinate, $H$ reduces to minus the time
derivative. -/
theorem heatOp_comp_snd {N : ℕ} (g : ℝ → ℝ) (z : SpaceTime N) :
    heatOp (fun w : SpaceTime N ↦ g w.2) z = -deriv g z.2 := by
  simp [heatOp_def]

/-- The heat operator on the time coordinate $z \mapsto z.2$ equals $-1$. -/
theorem heatOp_snd {N : ℕ} (z : SpaceTime N) :
    heatOp (fun w : SpaceTime N ↦ w.2) z = -1 := by
  simpa using heatOp_comp_snd id z

/-- The heat operator on the squared spatial norm $z \mapsto \|z.1\|^2$ equals $2 N$. -/
theorem heatOp_norm_fst_sq {N : ℕ} (z : SpaceTime N) :
    heatOp (fun w : SpaceTime N ↦ ‖w.1‖ ^ 2) z = 2 * (N : ℝ) := by
  rw [heatOp_comp_fst (fun x ↦ ‖x‖ ^ 2), TauCeti.laplacian_norm_sq, finrank_euclideanSpace,
    Fintype.card_fin]

/-- The heat operator on the paraboloid polynomial $w(x, t) = t - |x|^2$ equals $-(2 N + 1)$. -/
theorem heatOp_caloricParaboloidPoly {N : ℕ} (z : SpaceTime N) :
    heatOp (caloricParaboloidPoly N) z = -(2 * (N : ℝ) + 1) := by
  rw [caloricParaboloidPoly_def,
    heatOp_fun_sub contDiff_snd.contDiffAt (contDiff_fst.norm_sq ℝ).contDiffAt,
    heatOp_snd, heatOp_norm_fst_sq]
  ring

/-- Leibniz product rule for the heat operator: for functions $u, v$ of class $C^2$ at $z$,
$H(u v) = u H v + v H u + 2 \langle \nabla_x u, \nabla_x v \rangle$. -/
theorem heatOp_mul {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (fun w ↦ u w * v w) z =
      u z * heatOp v z + v z * heatOp u z +
        2 * inner ℝ (gradient (fun x ↦ u (x, z.2)) z.1) (gradient (fun x ↦ v (x, z.2)) z.1) := by
  have hux := contDiffAt_spatialSlice hu
  have hvx := contDiffAt_spatialSlice hv
  have hut := (contDiffAt_temporalSlice hu).differentiableAt (by norm_num)
  have hvt := (contDiffAt_temporalSlice hv).differentiableAt (by norm_num)
  simp only [heatOp_def, hux.laplacian_fun_mul hvx, deriv_fun_mul hut hvt]
  ring

private theorem spatialLaplacian_eq_sum_fderiv {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {z : SpaceTime N}
    (hz : z ∈ Ω) :
    Δ (fun x ↦ u (x, z.2)) z.1 =
      ∑ i : Fin N,
        fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.basisFun (Fin N) ℝ i, 0)) z
          (EuclideanSpace.basisFun (Fin N) ℝ i, 0) := by
  set b := EuclideanSpace.basisFun (Fin N) ℝ
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, z.2)) z.1 :=
    contDiffAt_spatialSlice (hu.contDiffAt (hΩ.mem_nhds hz))
  have hux1 : DifferentiableAt ℝ (fderiv ℝ fun x ↦ u (x, z.2)) z.1 :=
    (hux.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hux1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfst : (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (b i)) =ᶠ[𝓝 z.1]
      fun y ↦ fderiv ℝ u (y, z.2) (b i, 0) := by
    have hmem : ∀ᶠ y in 𝓝 z.1, (y, z.2) ∈ Ω :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hΩ.mem_nhds hz)
    filter_upwards [hmem] with y hy
    have huy : DifferentiableAt ℝ u (y, z.2) :=
      (hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hy)
    have hcomp := huy.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y z.2)
    rw [show (fun x ↦ u (x, z.2)) = u ∘ fun x ↦ (x, z.2) from rfl, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hg_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w (b i, 0)) z :=
    ((hu1.clm_apply contDiffOn_const).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hz)
  have hcomp2 := hg_diff.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  rw [hfst.fderiv_eq,
    show (fun y ↦ fderiv ℝ u (y, z.2) (b i, 0)) =
      (fun w ↦ fderiv ℝ u w (b i, 0)) ∘ fun y ↦ (y, z.2) from rfl,
    hcomp2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

private theorem temporalDeriv_eq_fderiv {N : ℕ} {u : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : DifferentiableAt ℝ u z) :
    deriv (fun t ↦ u (z.1, t)) z.2 = fderiv ℝ u z (0, 1) := by
  have h := (hu.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).hasDerivAt
  rw [show (fun t ↦ u (z.1, t)) = u ∘ fun t ↦ (z.1, t) from rfl, h.deriv]
  simp

private theorem continuousOn_sum {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} {Ω : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) Ω) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If $u$ is of class $C^2$ on an open set $\Omega \subseteq \mathbb{R}^N \times \mathbb{R}$,
then $H u$ is continuous on $\Omega$. -/
theorem continuousOn_heatOp {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (heatOp u) Ω := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hlap_cont : ContinuousOn
      (fun z ↦ ∑ i : Fin N, fderiv ℝ (fderiv ℝ u) z (b i, 0) (b i, 0)) Ω :=
    continuousOn_sum Finset.univ fun i _ ↦
      ((hu2.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hder_cont : ContinuousOn (fun z ↦ fderiv ℝ u z (0, 1)) Ω :=
    hu1.continuousOn.clm_apply continuousOn_const
  refine (hlap_cont.sub hder_cont).congr fun z hz ↦ ?_
  have hud1 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hud : DifferentiableAt ℝ u z :=
    (hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)
  rw [heatOp_def, spatialLaplacian_eq_sum_fderiv hΩ hu hz, temporalDeriv_eq_fderiv hud]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_clm_apply hud1 (differentiableAt_const (b i, (0 : ℝ)))]
  simp [b]

/-- Global continuity of $H u$ when $u$ is of class $C^2$ on $\mathbb{R}^N \times \mathbb{R}$. -/
theorem continuous_heatOp_of_contDiff {N : ℕ} {u : SpaceTime N → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (heatOp u) :=
  continuousOn_univ.mp (continuousOn_heatOp isOpen_univ hu.contDiffOn)

/-- The heat operator loses at most two derivatives: if $u$ is $C^{m + 2}$, then $H u$ is $C^m$. -/
theorem contDiff_heatOp {N : ℕ} {m n : WithTop ℕ∞} {u : SpaceTime N → ℝ}
    (hu : ContDiff ℝ n u) (hm : m + 2 ≤ n) :
    ContDiff ℝ m (heatOp u) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have h1 : ContDiff ℝ (m + 1) (fderiv ℝ u) :=
    hu.fderiv_right (by convert hm using 1; norm_num [add_assoc])
  have h2 : ContDiff ℝ m (fderiv ℝ (fderiv ℝ u)) := h1.fderiv_right le_rfl
  have h1' : ContDiff ℝ m (fderiv ℝ u) := h1.of_le le_self_add
  have hu2 : ContDiff ℝ 2 u := hu.of_le (le_add_self.trans hm)
  have hfun : heatOp u = fun z ↦
      (∑ i : Fin N, fderiv ℝ (fderiv ℝ u) z (b i, 0) (b i, 0)) - fderiv ℝ u z (0, 1) := by
    ext z
    have hud1 : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
    rw [heatOp_def, spatialLaplacian_eq_sum_fderiv isOpen_univ hu2.contDiffOn (mem_univ z),
      temporalDeriv_eq_fderiv (hu2.differentiable (by norm_num) z)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_clm_apply hud1 (differentiableAt_const (b i, (0 : ℝ)))]
    simp [b]
  rw [hfun]
  exact (ContDiff.sum fun i _ ↦ (h2.clm_apply contDiff_const).clm_apply contDiff_const).sub
    (h1'.clm_apply contDiff_const)

end Papers.arxiv_2106_10475

end
