module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Damianos Iosifidis, "Solving Linear Tensor Equations II: Including Parity Odd Terms in
4-dimensions", arXiv:2112.07975 (staged 2021-12-15), https://arxiv.org/abs/2112.07975.
Original paper copyright (c) 2021 Damianos Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.VolumeForm

/-!
# Tensor Traces, Parity-Odd Dualizations, and the 30-Parameter Linear Tensor Operator

This module formalizes the basis-free algebraic objects of Sections 2 and 3 of Damianos Iosifidis,
*"Solving Linear Tensor Equations II: Including Parity Odd Terms in $4$-dimensions"*
(`arXiv:2112.07975`, staged 2021-12-15), on any $4$-dimensional real vector space `(V, g, o)`
equipped with a nondegenerate bilinear form `g` and an orientation `o : Orientation ℝ V (Fin 4)`:

- The three metric contractions `trace1`, `trace2`, `trace3` ($N^{(1)}_\mu, N^{(2)}_\mu,
  N^{(3)}_\mu$) of a covariant rank-$3$ tensor `N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ`.
- The three parity-odd Levi-Civita dualizations `parityDual1`, `parityDual2`, `parityDual3`
  ($M^{(1)}_{\lambda\alpha\beta}, M^{(2)}_{\nu\alpha\beta}, M^{(3)}_{\mu\alpha\beta}$) and their
  last-pair antisymmetry.
- The axial pseudo-trace `axialTrace` ($M_\alpha = N^{(4)}_\alpha$).
- The $30$-parameter linear tensor operator `linearTensorOp` (`\label{eq1}` LHS) as an `ℝ`-linear
  endomorphism of `V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ`, together with its parity behavior under negating
  both the orientation `o` and the pseudo-scalar parameters `(bmat, b, c)`.

## Main declarations

- `Papers.arxiv_2112_07975.mkRank3`, `Papers.arxiv_2112_07975.alt4ToLinear`,
  `Papers.arxiv_2112_07975.doubleContract`, `Papers.arxiv_2112_07975.tripleContract`:
  multilinear constructors and basis-free double/triple metric contractions.
- `Papers.arxiv_2112_07975.perm1Op`, `Papers.arxiv_2112_07975.perm2Op`,
  `Papers.arxiv_2112_07975.perm3Op`, `Papers.arxiv_2112_07975.perm4Op`,
  `Papers.arxiv_2112_07975.perm5Op`: the five nontrivial $S_3$ index-permutation operators on
  rank-$3$ covariant tensors.
- `Papers.arxiv_2112_07975.trace1`, `Papers.arxiv_2112_07975.trace2`,
  `Papers.arxiv_2112_07975.trace3`, `Papers.arxiv_2112_07975.traceFin3`: metric trace covectors
  of a rank-$3$ covariant tensor.
- `Papers.arxiv_2112_07975.parityDual1`, `Papers.arxiv_2112_07975.parityDual2`,
  `Papers.arxiv_2112_07975.parityDual3`, `Papers.arxiv_2112_07975.parityDualFin3`: parity-odd
  rank-$3$ dualizations via `LinearMap.BilinForm.volumeForm`.
- `Papers.arxiv_2112_07975.axialTrace`: the $4$th pseudo-trace covector $M_\alpha$.
- `Papers.arxiv_2112_07975.covectorMetric1`, `Papers.arxiv_2112_07975.covectorMetric2`,
  `Papers.arxiv_2112_07975.covectorMetric3`, `Papers.arxiv_2112_07975.epsCovector`:
  metric-covector and Levi-Civita-covector rank-$3$ builders.
- `Papers.arxiv_2112_07975.linearTensorOp`, `Papers.arxiv_2112_07975.linearTensorOp_apply`,
  `Papers.arxiv_2112_07975.linearTensorOp_neg_orientation`: the $30$-parameter linear tensor
  operator and its orientation-reversal parity law.

## Source correspondence

- Section 2, Definition 1 (lines 93–98): `trace1`, `trace2`, `trace3`.
- Section 2, Definition 2 (lines 99–108): `parityDual1`, `parityDual2`, `parityDual3`,
  `axialTrace`.
- Section 3, `\label{eq1}` (lines 114–120): `linearTensorOp`.

## Formalization Notes

None for Definitions 1–2 and `\label{eq1}` themselves (using the lowered axial covector
$M_\alpha = g_{\alpha\beta} M^\beta$ directly as written in `\label{eq1}`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2112_07975

noncomputable section

section BasicHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Construct a curried `ℝ`-trilinear form `V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ` from a function linear in
each argument. -/
def mkRank3 (f : V → V → V → ℝ)
    (hadd₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hsmul₁ : ∀ (r : ℝ) u v w, f (r • u) v w = r * f u v w)
    (hadd₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hsmul₂ : ∀ (r : ℝ) u v w, f u (r • v) w = r * f u v w)
    (hadd₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hsmul₃ : ∀ (r : ℝ) u v w, f u v (r • w) = r * f u v w) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u := LinearMap.mk₂ ℝ (fun v w ↦ f u v w)
    (hadd₂ u) (fun r v w ↦ hsmul₂ r u v w) (hadd₃ u) (fun r v w ↦ hsmul₃ r u v w)
  map_add' u₁ u₂ := by ext v w; exact hadd₁ u₁ u₂ v w
  map_smul' r u := by ext v w; exact hsmul₁ r u v w

@[simp, grind =]
theorem mkRank3_apply (f : V → V → V → ℝ)
    (hadd₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hsmul₁ : ∀ (r : ℝ) u v w, f (r • u) v w = r * f u v w)
    (hadd₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hsmul₂ : ∀ (r : ℝ) u v w, f u (r • v) w = r * f u v w)
    (hadd₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hsmul₃ : ∀ (r : ℝ) u v w, f u v (r • w) = r * f u v w) (u v w : V) :
    mkRank3 f hadd₁ hsmul₁ hadd₂ hsmul₂ hadd₃ hsmul₃ u v w = f u v w :=
  rfl

/-- Permutation `(u, v, w) ↦ N w u v` as a linear automorphism on rank-$3$ tensors. -/
def perm1Op : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun N := mkRank3 (fun u v w ↦ N w u v)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  map_add' _ _ := by ext _ _ _; simp
  map_smul' _ _ := by ext _ _ _; simp

@[simp, grind =]
theorem perm1Op_apply (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    perm1Op N u v w = N w u v :=
  rfl

/-- Permutation `(u, v, w) ↦ N v w u` as a linear automorphism on rank-$3$ tensors. -/
def perm2Op : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun N := mkRank3 (fun u v w ↦ N v w u)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  map_add' _ _ := by ext _ _ _; simp
  map_smul' _ _ := by ext _ _ _; simp

@[simp, grind =]
theorem perm2Op_apply (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    perm2Op N u v w = N v w u :=
  rfl

/-- Permutation `(u, v, w) ↦ N u w v` as a linear automorphism on rank-$3$ tensors. -/
def perm3Op : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun N := mkRank3 (fun u v w ↦ N u w v)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  map_add' _ _ := by ext _ _ _; simp
  map_smul' _ _ := by ext _ _ _; simp

@[simp, grind =]
theorem perm3Op_apply (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    perm3Op N u v w = N u w v :=
  rfl

/-- Permutation `(u, v, w) ↦ N w v u` as a linear automorphism on rank-$3$ tensors. -/
def perm4Op : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun N := mkRank3 (fun u v w ↦ N w v u)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  map_add' _ _ := by ext _ _ _; simp
  map_smul' _ _ := by ext _ _ _; simp

@[simp, grind =]
theorem perm4Op_apply (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    perm4Op N u v w = N w v u :=
  rfl

/-- Permutation `(u, v, w) ↦ N v u w` as a linear automorphism on rank-$3$ tensors. -/
def perm5Op : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun N := mkRank3 (fun u v w ↦ N v u w)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  map_add' _ _ := by ext _ _ _; simp
  map_smul' _ _ := by ext _ _ _; simp

@[simp, grind =]
theorem perm5Op_apply (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    perm5Op N u v w = N v u w :=
  rfl

/-- View an alternating `4`-form on `V` as a `4`-fold curried `ℝ`-linear form. -/
def alt4ToLinear (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun a := mkRank3 (fun b c d ↦ φ ![a, b, c, d])
    (fun b₁ b₂ c d ↦ by
      have h : ![a, b₁ + b₂, c, d] = Function.update ![a, b₁, c, d] 1 (b₁ + b₂) := by
        ext i; fin_cases i <;> rfl
      have h₁ : Function.update ![a, b₁, c, d] 1 b₁ = ![a, b₁, c, d] := by
        ext i; fin_cases i <;> rfl
      have h₂ : Function.update ![a, b₁, c, d] 1 b₂ = ![a, b₂, c, d] := by
        ext i; fin_cases i <;> rfl
      rw [h, φ.map_update_add, h₁, h₂])
    (fun r b c d ↦ by
      have h : ![a, r • b, c, d] = Function.update ![a, b, c, d] 1 (r • b) := by
        ext i; fin_cases i <;> rfl
      have h₁ : Function.update ![a, b, c, d] 1 b = ![a, b, c, d] := by
        ext i; fin_cases i <;> rfl
      rw [h, φ.map_update_smul, h₁, smul_eq_mul])
    (fun b c₁ c₂ d ↦ by
      have h : ![a, b, c₁ + c₂, d] = Function.update ![a, b, c₁, d] 2 (c₁ + c₂) := by
        ext i; fin_cases i <;> rfl
      have h₁ : Function.update ![a, b, c₁, d] 2 c₁ = ![a, b, c₁, d] := by
        ext i; fin_cases i <;> rfl
      have h₂ : Function.update ![a, b, c₁, d] 2 c₂ = ![a, b, c₂, d] := by
        ext i; fin_cases i <;> rfl
      rw [h, φ.map_update_add, h₁, h₂])
    (fun r b c d ↦ by
      have h : ![a, b, r • c, d] = Function.update ![a, b, c, d] 2 (r • c) := by
        ext i; fin_cases i <;> rfl
      have h₁ : Function.update ![a, b, c, d] 2 c = ![a, b, c, d] := by
        ext i; fin_cases i <;> rfl
      rw [h, φ.map_update_smul, h₁, smul_eq_mul])
    (fun b c d₁ d₂ ↦ by
      have h : ![a, b, c, d₁ + d₂] = Function.update ![a, b, c, d₁] 3 (d₁ + d₂) := by
        ext i; fin_cases i <;> rfl
      have h₁ : Function.update ![a, b, c, d₁] 3 d₁ = ![a, b, c, d₁] := by
        ext i; fin_cases i <;> rfl
      have h₂ : Function.update ![a, b, c, d₁] 3 d₂ = ![a, b, c, d₂] := by
        ext i; fin_cases i <;> rfl
      rw [h, φ.map_update_add, h₁, h₂])
    (fun r b c d ↦ by
      have h : ![a, b, c, r • d] = Function.update ![a, b, c, d] 3 (r • d) := by
        ext i; fin_cases i <;> rfl
      have h₁ : Function.update ![a, b, c, d] 3 d = ![a, b, c, d] := by
        ext i; fin_cases i <;> rfl
      rw [h, φ.map_update_smul, h₁, smul_eq_mul])
  map_add' a₁ a₂ := by
    ext b c d
    have h : ![a₁ + a₂, b, c, d] = Function.update ![a₁, b, c, d] 0 (a₁ + a₂) := by
      ext i; fin_cases i <;> rfl
    have h₁ : Function.update ![a₁, b, c, d] 0 a₁ = ![a₁, b, c, d] := by
      ext i; fin_cases i <;> rfl
    have h₂ : Function.update ![a₁, b, c, d] 0 a₂ = ![a₂, b, c, d] := by
      ext i; fin_cases i <;> rfl
    simp only [mkRank3_apply, LinearMap.add_apply]
    rw [h, φ.map_update_add, h₁, h₂]
  map_smul' r a := by
    ext b c d
    have h : ![r • a, b, c, d] = Function.update ![a, b, c, d] 0 (r • a) := by
      ext i; fin_cases i <;> rfl
    have h₁ : Function.update ![a, b, c, d] 0 a = ![a, b, c, d] := by
      ext i; fin_cases i <;> rfl
    simp only [mkRank3_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [h, φ.map_update_smul, h₁, smul_eq_mul]

@[simp, grind =]
theorem alt4ToLinear_apply (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) :
    alt4ToLinear φ a b c d = φ ![a, b, c, d] :=
  rfl

/-- Basis-free double metric contraction of a `4`-linear map `T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W`
contracting `(slot 0, slot 1)` and `(slot 2, slot 3)` against `g`. -/
def doubleContract [FiniteDimensional ℝ V] (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) : W :=
  g.metricContract hnd <| LinearMap.mk₂ ℝ (fun x₁ y₁ ↦ g.metricContract hnd (T x₁ y₁))
    (fun u₁ u₂ v ↦ by
      have h : T (u₁ + u₂) v = T u₁ v + T u₂ v := by simp
      simp only [h, g.metricContract_eq_sum_dualBasis hnd _ (Module.finBasis ℝ V),
        LinearMap.add_apply, Finset.sum_add_distrib])
    (fun r u v ↦ by
      have h : T (r • u) v = r • T u v := by simp
      simp only [h, g.metricContract_eq_sum_dualBasis hnd _ (Module.finBasis ℝ V),
        LinearMap.smul_apply, Finset.smul_sum])
    (fun u v₁ v₂ ↦ by
      have h : T u (v₁ + v₂) = T u v₁ + T u v₂ := by simp
      simp only [h, g.metricContract_eq_sum_dualBasis hnd _ (Module.finBasis ℝ V),
        LinearMap.add_apply, Finset.sum_add_distrib])
    (fun r u v ↦ by
      have h : T u (r • v) = r • T u v := by simp
      simp only [h, g.metricContract_eq_sum_dualBasis hnd _ (Module.finBasis ℝ V),
        LinearMap.smul_apply, Finset.smul_sum])

/-- Dual-basis expansion of `doubleContract` in any finite basis `b`. -/
theorem doubleContract_eq_sum_dualBasis [FiniteDimensional ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    doubleContract g hnd T =
      ∑ i : ι, ∑ j : ι, T (g.dualBasis hnd b i) (b i) (g.dualBasis hnd b j) (b j) := by
  rw [doubleContract, g.metricContract_eq_sum_dualBasis hnd _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact g.metricContract_eq_sum_dualBasis hnd _ b

/-- Basis-free triple metric contraction of a `6`-linear map contracting `(0,1)`, `(2,3)`, and
`(4,5)` against `g`. -/
def tripleContract [FiniteDimensional ℝ V] (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) : W :=
  g.metricContract hnd <| LinearMap.mk₂ ℝ (fun x₁ y₁ ↦ doubleContract g hnd (T x₁ y₁))
    (fun u₁ u₂ v ↦ by
      have h : T (u₁ + u₂) v = T u₁ v + T u₂ v := by simp
      simp only [h, doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
        LinearMap.add_apply, Finset.sum_add_distrib])
    (fun r u v ↦ by
      have h : T (r • u) v = r • T u v := by simp
      simp only [h, doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
        LinearMap.smul_apply, Finset.smul_sum])
    (fun u v₁ v₂ ↦ by
      have h : T u (v₁ + v₂) = T u v₁ + T u v₂ := by simp
      simp only [h, doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
        LinearMap.add_apply, Finset.sum_add_distrib])
    (fun r u v ↦ by
      have h : T u (r • v) = r • T u v := by simp
      simp only [h, doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
        LinearMap.smul_apply, Finset.smul_sum])

/-- Dual-basis expansion of `tripleContract` in any finite basis `b`. -/
theorem tripleContract_eq_sum_dualBasis [FiniteDimensional ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    tripleContract g hnd T =
      ∑ i : ι, ∑ j : ι, ∑ k : ι,
        T (g.dualBasis hnd b i) (b i) (g.dualBasis hnd b j) (b j)
          (g.dualBasis hnd b k) (b k) := by
  rw [tripleContract, g.metricContract_eq_sum_dualBasis hnd _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact doubleContract_eq_sum_dualBasis g hnd _ b

private lemma dualBasis_eq_pseudoOrthonormal
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (k : ι) :
    g.dualBasis hnd b k = ε k • b k := by
  have hfn : (g.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff hnd b (fun i ↦ ε i • b i)).2 fun i j ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb i j]
    by_cases hij : i = j
    · subst hij; simpa [sq] using hε i
    · simp [hij, Ne.symm hij]
  exact congrFun hfn k

end BasicHelpers

section Traces

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)

/-- First metric contraction `N^{(1)}_μ = N_{αβμ} g^{αβ}` as an `ℝ`-linear map. -/
def trace1 : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V where
  toFun := g.metricContract hnd
  map_add' T₁ T₂ := by
    simp only [g.metricContract_eq_sum_dualBasis hnd _ (Module.finBasis ℝ V),
      LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' r T := by
    simp only [g.metricContract_eq_sum_dualBasis hnd _ (Module.finBasis ℝ V),
      LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

/-- Definitional unfolding of `Papers.arxiv_2112_07975.trace1`. -/
theorem trace1_def (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd N = g.metricContract hnd N :=
  rfl

/-- Dual-basis sum formula for `trace1`. -/
theorem trace1_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (v : V) :
    trace1 g hnd N v = ∑ k : ι, N (g.dualBasis hnd b k) (b k) v := by
  rw [trace1_def, g.metricContract_eq_sum_dualBasis hnd N b, LinearMap.coe_sum, Finset.sum_apply]

/-- Symmetric dual-basis sum formula for `trace1`. -/
theorem trace1_eq_sum_dualBasis_symm (hg : g.IsSymm) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (v : V) :
    trace1 g hnd N v = ∑ k : ι, N (b k) (g.dualBasis hnd b k) v := by
  rw [trace1_def, g.metricContract_eq_sum_dualBasis_symm hg hnd N b, LinearMap.coe_sum,
    Finset.sum_apply]

/-- Pseudo-orthonormal basis formula for `trace1`. -/
theorem trace1_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (v : V) :
    trace1 g hnd N v = ∑ k : ι, ε k * N (b k) (b k) v := by
  rw [trace1_def, g.metricContract_eq_sum_pseudoOrthonormal hnd N b ε hε hb, LinearMap.coe_sum,
    Finset.sum_apply]
  rfl

/-- Second metric contraction `N^{(2)}_μ = N_{αμβ} g^{αβ}` as an `ℝ`-linear map. -/
def trace2 : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V :=
  (trace1 g hnd).comp perm3Op

/-- Definitional unfolding of `Papers.arxiv_2112_07975.trace2`. -/
theorem trace2_def (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd N = g.metricContract hnd (perm3Op N) :=
  rfl

/-- Dual-basis sum formula for `trace2`. -/
theorem trace2_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (v : V) :
    trace2 g hnd N v = ∑ k : ι, N (g.dualBasis hnd b k) v (b k) := by
  rw [trace2_def, g.metricContract_eq_sum_dualBasis hnd _ b, LinearMap.coe_sum, Finset.sum_apply]
  rfl

/-- Symmetric dual-basis sum formula for `trace2`. -/
theorem trace2_eq_sum_dualBasis_symm (hg : g.IsSymm) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (v : V) :
    trace2 g hnd N v = ∑ k : ι, N (b k) v (g.dualBasis hnd b k) := by
  rw [trace2_def, g.metricContract_eq_sum_dualBasis_symm hg hnd _ b, LinearMap.coe_sum,
    Finset.sum_apply]
  rfl

/-- Pseudo-orthonormal basis formula for `trace2`. -/
theorem trace2_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (v : V) :
    trace2 g hnd N v = ∑ k : ι, ε k * N (b k) v (b k) := by
  rw [trace2_def, g.metricContract_eq_sum_pseudoOrthonormal hnd _ b ε hε hb, LinearMap.coe_sum,
    Finset.sum_apply]
  rfl

/-- Third metric contraction `N^{(3)}_μ = N_{μαβ} g^{αβ}` as an `ℝ`-linear map. -/
def trace3 : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V :=
  (trace1 g hnd).comp perm1Op

/-- Definitional unfolding of `Papers.arxiv_2112_07975.trace3`. -/
theorem trace3_def (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) :
    trace3 g hnd N v = g.metricTrace hnd (N v) := by
  rw [trace3, LinearMap.comp_apply, trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    g.metricTrace_eq_sum_dualBasis hnd (N v) (Module.finBasis ℝ V)]
  rfl

/-- Dual-basis sum formula for `trace3`. -/
theorem trace3_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (v : V) :
    trace3 g hnd N v = ∑ k : ι, N v (g.dualBasis hnd b k) (b k) := by
  rw [trace3_def, g.metricTrace_eq_sum_dualBasis hnd (N v) b]

/-- Symmetric dual-basis sum formula for `trace3`. -/
theorem trace3_eq_sum_dualBasis_symm (hg : g.IsSymm) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (v : V) :
    trace3 g hnd N v = ∑ k : ι, N v (b k) (g.dualBasis hnd b k) := by
  rw [trace3_def, g.metricTrace_eq_sum_dualBasis_symm hg hnd (N v) b]

/-- Pseudo-orthonormal basis formula for `trace3`. -/
theorem trace3_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (v : V) :
    trace3 g hnd N v = ∑ k : ι, ε k * N v (b k) (b k) := by
  rw [trace3_def, g.metricTrace_eq_sum_pseudoOrthonormal hnd (N v) b ε hε hb]

/-- Indexed family `i ↦ N^{(i+1)}` of the three metric traces as linear maps. -/
def traceFin3 : Fin 3 → (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V
  | 0 => trace1 g hnd
  | 1 => trace2 g hnd
  | 2 => trace3 g hnd

@[simp, grind =] theorem traceFin3_zero : traceFin3 g hnd 0 = trace1 g hnd := rfl
@[simp, grind =] theorem traceFin3_one : traceFin3 g hnd 1 = trace2 g hnd := rfl
@[simp, grind =] theorem traceFin3_two : traceFin3 g hnd 2 = trace3 g hnd := rfl

end Traces

section ParityDuals

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (hdim : Module.finrank ℝ V = 4)
  (o : Orientation ℝ V (Fin 4))

/-- First parity-odd dualization `M^{(1)}_{wuv} = N_{μνw} ε^{μν}_{uv}` as an `ℝ`-linear map. -/
def parityDual1 : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun N :=
    let ε := alt4ToLinear (g.volumeForm hdim o)
    let kern (w u v : V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x₁ y₁ ↦ LinearMap.mk₂ ℝ
          (fun x₂ y₂ ↦ N x₁ x₂ w * ε y₁ y₂ u v)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring))
        (fun _ _ _ ↦ by ext _ _; simp [add_mul])
        (fun _ _ _ ↦ by ext _ _; simp [mul_assoc])
        (fun _ _ _ ↦ by ext _ _; simp [mul_add])
        (fun _ _ _ ↦ by ext _ _; simp; ring)
    mkRank3 (fun w u v ↦ doubleContract g hnd (kern w u v))
      (fun w₁ w₂ u v ↦ by
        simp only [doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_add, add_mul, Finset.sum_add_distrib])
      (fun r w u v ↦ by
        simp only [doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun w u₁ u₂ v ↦ by
        simp only [doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
      (fun r w u v ↦ by
        simp only [doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun w u v₁ v₂ ↦ by
        simp only [doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_add, mul_add, Finset.sum_add_distrib])
      (fun r w u v ↦ by
        simp only [doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  map_add' N₁ N₂ := by
    ext w u v
    simp only [mkRank3_apply, doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
      LinearMap.mk₂_apply, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r N := by
    ext w u v
    simp only [mkRank3_apply, doubleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
      LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dual-basis expansion of `parityDual1`. -/
theorem parityDual1_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (w u v : V) :
    parityDual1 g hnd hdim o N w u v =
      ∑ i : ι, ∑ j : ι,
        N (g.dualBasis hnd b i) (g.dualBasis hnd b j) w *
          g.volumeForm hdim o ![b i, b j, u, v] := by
  change doubleContract g hnd _ = _
  rw [doubleContract_eq_sum_dualBasis g hnd _ b]
  rfl

/-- Pseudo-orthonormal basis expansion of `parityDual1`. -/
theorem parityDual1_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (w u v : V) :
    parityDual1 g hnd hdim o N w u v =
      ∑ i : ι, ∑ j : ι,
        ε i * ε j * N (b i) (b j) w * g.volumeForm hdim o ![b i, b j, u, v] := by
  rw [parityDual1_eq_sum_dualBasis g hnd hdim o N b w u v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb i,
    dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb j]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

@[simp] theorem parityDual1_neg_orientation (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual1 g hnd hdim (-o) N = -parityDual1 g hnd hdim o N := by
  ext w u v
  simp [parityDual1_eq_sum_dualBasis g hnd hdim _ N (Module.finBasis ℝ V)]

/-- Antisymmetry of `M^{(1)}` in its last two arguments. -/
theorem parityDual1_swap (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w u v : V) :
    parityDual1 g hnd hdim o N w u v = -parityDual1 g hnd hdim o N w v u := by
  simp only [parityDual1_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap :
      g.volumeForm hdim o ![Module.finBasis ℝ V i, Module.finBasis ℝ V j, u, v] =
        -g.volumeForm hdim o ![Module.finBasis ℝ V i, Module.finBasis ℝ V j, v, u] := by
    have hfun : ![Module.finBasis ℝ V i, Module.finBasis ℝ V j, v, u] =
        (![Module.finBasis ℝ V i, Module.finBasis ℝ V j, u, v]) ∘ Equiv.swap (2 : Fin 4) 3 := by
      ext k; fin_cases k <;> rfl
    rw [hfun, (g.volumeForm hdim o).map_swap _ (by decide : (2 : Fin 4) ≠ 3)]
    simp
  rw [hswap]; ring

/-- Self-vanishing of `M^{(1)}` when its last two arguments agree. -/
theorem parityDual1_self (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w u : V) :
    parityDual1 g hnd hdim o N w u u = 0 := by
  have h := parityDual1_swap g hnd hdim o N w u u
  linarith

/-- Second parity-odd dualization `M^{(2)}_{wuv} = N_{μwν} ε^{μν}_{uv}` as an `ℝ`-linear map. -/
def parityDual2 : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  (parityDual1 g hnd hdim o).comp perm3Op

/-- Definitional unfolding of `Papers.arxiv_2112_07975.parityDual2`. -/
theorem parityDual2_def :
    parityDual2 g hnd hdim o = (parityDual1 g hnd hdim o).comp perm3Op :=
  rfl

/-- Dual-basis expansion of `parityDual2`. -/
theorem parityDual2_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (w u v : V) :
    parityDual2 g hnd hdim o N w u v =
      ∑ i : ι, ∑ j : ι,
        N (g.dualBasis hnd b i) w (g.dualBasis hnd b j) *
          g.volumeForm hdim o ![b i, b j, u, v] := by
  rw [parityDual2, LinearMap.comp_apply, parityDual1_eq_sum_dualBasis g hnd hdim o _ b w u v]
  rfl

/-- Pseudo-orthonormal basis expansion of `parityDual2`. -/
theorem parityDual2_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (w u v : V) :
    parityDual2 g hnd hdim o N w u v =
      ∑ i : ι, ∑ j : ι,
        ε i * ε j * N (b i) w (b j) * g.volumeForm hdim o ![b i, b j, u, v] := by
  rw [parityDual2, LinearMap.comp_apply,
    parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb w u v]
  rfl

@[simp] theorem parityDual2_neg_orientation (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual2 g hnd hdim (-o) N = -parityDual2 g hnd hdim o N := by
  simp [parityDual2]

/-- Antisymmetry of `M^{(2)}` in its last two arguments. -/
theorem parityDual2_swap (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w u v : V) :
    parityDual2 g hnd hdim o N w u v = -parityDual2 g hnd hdim o N w v u :=
  parityDual1_swap g hnd hdim o (perm3Op N) w u v

/-- Self-vanishing of `M^{(2)}` when its last two arguments agree. -/
theorem parityDual2_self (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w u : V) :
    parityDual2 g hnd hdim o N w u u = 0 :=
  parityDual1_self g hnd hdim o (perm3Op N) w u

/-- Third parity-odd dualization `M^{(3)}_{wuv} = N_{wμν} ε^{μν}_{uv}` as an `ℝ`-linear map. -/
def parityDual3 : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  (parityDual1 g hnd hdim o).comp perm1Op

/-- Definitional unfolding of `Papers.arxiv_2112_07975.parityDual3`. -/
theorem parityDual3_def :
    parityDual3 g hnd hdim o = (parityDual1 g hnd hdim o).comp perm1Op :=
  rfl

/-- Dual-basis expansion of `parityDual3`. -/
theorem parityDual3_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (w u v : V) :
    parityDual3 g hnd hdim o N w u v =
      ∑ i : ι, ∑ j : ι,
        N w (g.dualBasis hnd b i) (g.dualBasis hnd b j) *
          g.volumeForm hdim o ![b i, b j, u, v] := by
  rw [parityDual3, LinearMap.comp_apply, parityDual1_eq_sum_dualBasis g hnd hdim o _ b w u v]
  rfl

/-- Pseudo-orthonormal basis expansion of `parityDual3`. -/
theorem parityDual3_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (w u v : V) :
    parityDual3 g hnd hdim o N w u v =
      ∑ i : ι, ∑ j : ι,
        ε i * ε j * N w (b i) (b j) * g.volumeForm hdim o ![b i, b j, u, v] := by
  rw [parityDual3, LinearMap.comp_apply,
    parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb w u v]
  rfl

@[simp] theorem parityDual3_neg_orientation (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual3 g hnd hdim (-o) N = -parityDual3 g hnd hdim o N := by
  simp [parityDual3]

/-- Antisymmetry of `M^{(3)}` in its last two arguments. -/
theorem parityDual3_swap (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w u v : V) :
    parityDual3 g hnd hdim o N w u v = -parityDual3 g hnd hdim o N w v u :=
  parityDual1_swap g hnd hdim o (perm1Op N) w u v

/-- Self-vanishing of `M^{(3)}` when its last two arguments agree. -/
theorem parityDual3_self (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w u : V) :
    parityDual3 g hnd hdim o N w u u = 0 :=
  parityDual1_self g hnd hdim o (perm1Op N) w u

/-- Indexed family `i ↦ M^{(i+1)}` of the three parity-odd dualizations as linear maps. -/
def parityDualFin3 :
    Fin 3 → (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  | 0 => parityDual1 g hnd hdim o
  | 1 => parityDual2 g hnd hdim o
  | 2 => parityDual3 g hnd hdim o

@[simp, grind =] theorem parityDualFin3_zero :
    parityDualFin3 g hnd hdim o 0 = parityDual1 g hnd hdim o := rfl
@[simp, grind =] theorem parityDualFin3_one :
    parityDualFin3 g hnd hdim o 1 = parityDual2 g hnd hdim o := rfl
@[simp, grind =] theorem parityDualFin3_two :
    parityDualFin3 g hnd hdim o 2 = parityDual3 g hnd hdim o := rfl

/-- Axial pseudo-trace covector `M_u = ε_u{}^{μνλ} N_{μνλ} = N^{(4)}_u` as an `ℝ`-linear map. -/
def axialTrace : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V where
  toFun N :=
    let ε := alt4ToLinear (g.volumeForm hdim o)
    let kern (u : V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x₁ y₁ ↦ LinearMap.mk₂ ℝ
          (fun x₂ y₂ ↦ LinearMap.mk₂ ℝ
              (fun x₃ y₃ ↦ ε u y₁ y₂ y₃ * N x₁ x₂ x₃)
            (fun _ _ _ ↦ by simp only [map_add, mul_add])
            (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
            (fun _ _ _ ↦ by simp only [map_add, add_mul])
            (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))
          (fun _ _ _ ↦ by ext _ _; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply,
            mul_add])
          (fun _ _ _ ↦ by ext _ _; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul]; ring)
          (fun _ _ _ ↦ by ext _ _; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply,
            add_mul])
          (fun _ _ _ ↦ by ext _ _; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul]; ring))
        (fun _ _ _ ↦ by ext _ _ _ _; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply,
          mul_add])
        (fun _ _ _ ↦ by ext _ _ _ _; simp only [LinearMap.mk₂_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by ext _ _ _ _; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply,
          add_mul])
        (fun _ _ _ ↦ by ext _ _ _ _; simp only [LinearMap.mk₂_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul]; ring)
    { toFun := fun u ↦ tripleContract g hnd (kern u)
      map_add' := fun u₁ u₂ ↦ by
        simp only [tripleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [tripleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V), kern,
          LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' N₁ N₂ := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp only [tripleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
      LinearMap.mk₂_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r N := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp only [tripleContract_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
      LinearMap.mk₂_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dual-basis expansion of `axialTrace`. -/
theorem axialTrace_eq_sum_dualBasis (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u : V) :
    axialTrace g hnd hdim o N u =
      ∑ i : ι, ∑ j : ι, ∑ k : ι,
        g.volumeForm hdim o ![u, b i, b j, b k] *
          N (g.dualBasis hnd b i) (g.dualBasis hnd b j) (g.dualBasis hnd b k) := by
  change tripleContract g hnd _ = _
  rw [tripleContract_eq_sum_dualBasis g hnd _ b]
  rfl

/-- Pseudo-orthonormal basis expansion of `axialTrace`. -/
theorem axialTrace_eq_sum_pseudoOrthonormal (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (u : V) :
    axialTrace g hnd hdim o N u =
      ∑ i : ι, ∑ j : ι, ∑ k : ι,
        ε i * ε j * ε k * g.volumeForm hdim o ![u, b i, b j, b k] * N (b i) (b j) (b k) := by
  rw [axialTrace_eq_sum_dualBasis g hnd hdim o N b u]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb i,
    dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb j,
    dualBasis_eq_pseudoOrthonormal g hnd b ε hε hb k]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

@[simp] theorem axialTrace_neg_orientation (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim (-o) N = -axialTrace g hnd hdim o N := by
  ext u
  simp [axialTrace_eq_sum_dualBasis g hnd hdim _ N (Module.finBasis ℝ V)]

end ParityDuals

section LinearOperator

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V)

/-- Rank-$3$ tensor `(u, v, w) ↦ f v * g u w` corresponding to `f_μ g_{αν}`. -/
def covectorMetric1 : Module.Dual ℝ V →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun f := mkRank3 (fun u v w ↦ f v * g u w)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [add_mul]) (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp; ring)
  map_add' _ _ := by ext _ _ _; simp [add_mul]
  map_smul' _ _ := by ext _ _ _; simp; ring

@[simp, grind =] theorem covectorMetric1_apply (f : Module.Dual ℝ V) (u v w : V) :
    covectorMetric1 g f u v w = f v * g u w := rfl

/-- Rank-$3$ tensor `(u, v, w) ↦ f w * g u v` corresponding to `f_ν g_{αμ}`. -/
def covectorMetric2 : Module.Dual ℝ V →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun f := mkRank3 (fun u v w ↦ f w * g u v)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [add_mul]) (fun _ _ _ _ ↦ by simp; ring)
  map_add' _ _ := by ext _ _ _; simp [add_mul]
  map_smul' _ _ := by ext _ _ _; simp; ring

@[simp, grind =] theorem covectorMetric2_apply (f : Module.Dual ℝ V) (u v w : V) :
    covectorMetric2 g f u v w = f w * g u v := rfl

/-- Rank-$3$ tensor `(u, v, w) ↦ f u * g v w` corresponding to `f_α g_{μν}`. -/
def covectorMetric3 : Module.Dual ℝ V →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun f := mkRank3 (fun u v w ↦ f u * g v w)
    (fun _ _ _ _ ↦ by simp [add_mul]) (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp; ring)
  map_add' _ _ := by ext _ _ _; simp [add_mul]
  map_smul' _ _ := by ext _ _ _; simp; ring

@[simp, grind =] theorem covectorMetric3_apply (f : Module.Dual ℝ V) (u v w : V) :
    covectorMetric3 g f u v w = f u * g v w := rfl

section EpsCovector

variable [FiniteDimensional ℝ V] (hnd : g.Nondegenerate) (hdim : Module.finrank ℝ V = 4)
  (o : Orientation ℝ V (Fin 4))

/-- Rank-$3$ tensor `(u, v, w) ↦ ε(f♯, u, v, w)` corresponding to `ε_{ραμν} f^ρ`. -/
def epsCovector : Module.Dual ℝ V →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  toFun f := (alt4ToLinear (g.volumeForm hdim o)) (g.metricSharp hnd f)
  map_add' f₁ f₂ := by simp only [map_add]
  map_smul' r f := by simp

@[simp, grind =] theorem epsCovector_apply (f : Module.Dual ℝ V) (u v w : V) :
    epsCovector g hnd hdim o f u v w = g.volumeForm hdim o ![g.metricSharp hnd f, u, v, w] :=
  rfl

@[simp] theorem epsCovector_neg_orientation (f : Module.Dual ℝ V) :
    epsCovector g hnd hdim (-o) f = -epsCovector g hnd hdim o f := by
  ext u v w
  simp

/-- The $30$-parameter $4$-dimensional linear tensor operator on `(V, g, o)`, packaged as an
`ℝ`-linear endomorphism of rank-$3$ covariant tensors `V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ`. -/
def linearTensorOp (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  a 0 • LinearMap.id + a 1 • perm1Op + a 2 • perm2Op +
    a 3 • perm3Op + a 4 • perm4Op + a 5 • perm5Op +
    ∑ i : Fin 3,
      (a₇ i • (covectorMetric1 g).comp (traceFin3 g hnd i) +
       a₈ i • (covectorMetric2 g).comp (traceFin3 g hnd i) +
       a₉ i • (covectorMetric3 g).comp (traceFin3 g hnd i)) +
    ∑ i : Fin 3,
      (bmat i 0 • parityDualFin3 g hnd hdim o i +
       bmat i 1 • perm1Op.comp (parityDualFin3 g hnd hdim o i) +
       bmat i 2 • perm2Op.comp (parityDualFin3 g hnd hdim o i)) +
    ∑ i : Fin 3, b i • (epsCovector g hnd hdim o).comp (traceFin3 g hnd i) +
    (c 0 • (covectorMetric1 g).comp (axialTrace g hnd hdim o) +
     c 1 • (covectorMetric2 g).comp (axialTrace g hnd hdim o) +
     c 2 • (covectorMetric3 g).comp (axialTrace g hnd hdim o))

/-- Expansion of `linearTensorOp ... N` as a sum of elementary operators evaluated on `N`. -/
theorem linearTensorOp_eq (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N =
      a 0 • N + a 1 • perm1Op N + a 2 • perm2Op N +
        a 3 • perm3Op N + a 4 • perm4Op N + a 5 • perm5Op N +
        ∑ i : Fin 3,
          (a₇ i • covectorMetric1 g (traceFin3 g hnd i N) +
           a₈ i • covectorMetric2 g (traceFin3 g hnd i N) +
           a₉ i • covectorMetric3 g (traceFin3 g hnd i N)) +
        ∑ i : Fin 3,
          (bmat i 0 • parityDualFin3 g hnd hdim o i N +
           bmat i 1 • perm1Op (parityDualFin3 g hnd hdim o i N) +
           bmat i 2 • perm2Op (parityDualFin3 g hnd hdim o i N)) +
        ∑ i : Fin 3, b i • epsCovector g hnd hdim o (traceFin3 g hnd i N) +
        (c 0 • covectorMetric1 g (axialTrace g hnd hdim o N) +
         c 1 • covectorMetric2 g (axialTrace g hnd hdim o N) +
         c 2 • covectorMetric3 g (axialTrace g hnd hdim o N)) := by
  ext u v w
  simp only [linearTensorOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, perm1Op_apply, perm2Op_apply, perm3Op_apply,
    perm4Op_apply, perm5Op_apply, covectorMetric1_apply, covectorMetric2_apply,
    covectorMetric3_apply, epsCovector_apply, smul_eq_mul]

/-- Term-by-term evaluation formula for `linearTensorOp`. -/
@[simp, grind =]
theorem linearTensorOp_apply (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N u v w =
      a 0 * N u v w + a 1 * N w u v + a 2 * N v w u +
        a 3 * N u w v + a 4 * N w v u + a 5 * N v u w +
        ∑ i : Fin 3,
          (a₇ i * traceFin3 g hnd i N v * g u w +
           a₈ i * traceFin3 g hnd i N w * g u v +
           a₉ i * traceFin3 g hnd i N u * g v w) +
        ∑ i : Fin 3,
          (bmat i 0 * parityDualFin3 g hnd hdim o i N u v w +
           bmat i 1 * parityDualFin3 g hnd hdim o i N w u v +
           bmat i 2 * parityDualFin3 g hnd hdim o i N v w u) +
        g.volumeForm hdim o ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] +
        (c 0 * axialTrace g hnd hdim o N v * g u w +
         c 1 * axialTrace g hnd hdim o N w * g u v +
         c 2 * axialTrace g hnd hdim o N u * g v w) := by
  have heps :
      (∑ i : Fin 3, b i *
          g.volumeForm hdim o ![g.metricSharp hnd (traceFin3 g hnd i N), u, v, w]) =
        g.volumeForm hdim o
          ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] := by
    have hlin : (∑ i : Fin 3, b i • (epsCovector g hnd hdim o) (traceFin3 g hnd i N)) =
        epsCovector g hnd hdim o (∑ i : Fin 3, b i • traceFin3 g hnd i N) := by
      simp only [map_sum, map_smul]
    have hval := congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u v w) hlin
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, epsCovector_apply]
      using hval
  simp only [linearTensorOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, perm1Op_apply, perm2Op_apply, perm3Op_apply,
    perm4Op_apply, perm5Op_apply, covectorMetric1_apply, covectorMetric2_apply,
    covectorMetric3_apply, epsCovector_apply, smul_eq_mul, mul_assoc]
  rw [heps]

private lemma parityDualFin3_neg_orientation (i : Fin 3) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDualFin3 g hnd hdim (-o) i N = -parityDualFin3 g hnd hdim o i N := by
  fin_cases i <;> simp

/-- Reversing the orientation `o ↦ -o` while negating the pseudo-scalar parameters
`(bmat, b, c) ↦ (-bmat, -b, -c)` leaves `linearTensorOp` invariant. -/
theorem linearTensorOp_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    linearTensorOp g hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c := by
  ext N u v w
  simp only [linearTensorOp_apply, Pi.neg_apply, neg_mul]
  have htr :
      (∑ i : Fin 3, (-b i) • traceFin3 g hnd i N) =
        -(∑ i : Fin 3, b i • traceFin3 g hnd i N) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_smul]
  have heps :
      g.volumeForm hdim (-o)
          ![g.metricSharp hnd (∑ i : Fin 3, (-b i) • traceFin3 g hnd i N), u, v, w] =
        g.volumeForm hdim o
          ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] := by
    rw [htr, map_neg, LinearMap.BilinForm.volumeForm_neg_orientation, _root_.neg_apply]
    have hneg :
        ![-g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] =
          Function.update
            ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] 0
            (-g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N)) := by
      ext i; fin_cases i <;> rfl
    have horig :
        Function.update
            ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] 0
            (g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N)) =
          ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] := by
      ext i; fin_cases i <;> rfl
    rw [hneg, (g.volumeForm hdim o).map_update_neg, horig, neg_neg]
  have hdual :
      ∑ i : Fin 3,
          (-(bmat i 0 * parityDualFin3 g hnd hdim (-o) i N u v w) +
           -(bmat i 1 * parityDualFin3 g hnd hdim (-o) i N w u v) +
           -(bmat i 2 * parityDualFin3 g hnd hdim (-o) i N v w u)) =
        ∑ i : Fin 3,
          (bmat i 0 * parityDualFin3 g hnd hdim o i N u v w +
           bmat i 1 * parityDualFin3 g hnd hdim o i N w u v +
           bmat i 2 * parityDualFin3 g hnd hdim o i N v w u) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [parityDualFin3_neg_orientation]
    simp only [LinearMap.neg_apply]
    ring
  rw [heps, hdual, axialTrace_neg_orientation]
  simp only [LinearMap.neg_apply]
  ring

end EpsCovector

end LinearOperator

end

end Papers.arxiv_2112_07975
