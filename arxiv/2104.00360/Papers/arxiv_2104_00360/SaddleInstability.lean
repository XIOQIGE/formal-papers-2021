module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360v1, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00360.SyncDiffeo
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Linter.Style
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Unstable Critical Points and Strict-Saddle Instability of `hSM`

Formalization of `Definition 4.1` (`bare_jrnl.tex:1136-1140`) and
`Lemma 4.2` (`bare_jrnl.tex:1154-1156`) for
*Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal
constraints* (`arXiv:2104.00360v1`).

## Main declarations

- `Papers.arxiv_2104_00360.unstableCriticalPoints`,
  `Papers.arxiv_2104_00360.IsUnstableCriticalPoint`: set $\mathcal{A}_g^*$ of fixed points of
  `hSM` whose complexified tangent differential has an eigenvalue of modulus strictly greater than
  one (`Definition 4.1`).
- `Papers.arxiv_2104_00360.tangInner`, `Papers.arxiv_2104_00360.tangentHessOp`,
  `Papers.arxiv_2104_00360.gsSplitM`, `Papers.arxiv_2104_00360.gsSplitN`,
  `Papers.arxiv_2104_00360.gsDiagQ`, `Papers.arxiv_2104_00360.dhSMTangentOp`: tangent-space
  inner product, Riemannian Hessian operator, Gauss–Seidel splitting, and differential operator.
- `Papers.arxiv_2104_00360.dhSMTangentOp_lyapunov`,
  `Papers.arxiv_2104_00360.dhSMTangentOp_no_unit_circle_eigenvalue_ne_one`,
  `Papers.arxiv_2104_00360.dhSMTangentOp_maxGenEigenspace_one`: Gauss–Seidel Lyapunov identity,
  absence of non-`1` unit-circle eigenvalues, and semisimplicity at `1`.
- `Papers.arxiv_2104_00360.un_stable_fix`,
  `Papers.arxiv_2104_00360.un_stable_fix_subset`,
  `Papers.arxiv_2104_00360.un_stable_fix_of_sqrt_lt`,
  `Papers.arxiv_2104_00360.un_stable_fix_succ_sqrt_lt`,
  `Papers.arxiv_2104_00360.un_stable_fix_distributed`: every strict saddle point of
  `bmObjective M` is an unstable critical point of `hSM` (`Lemma 4.2`).

## Source correspondence

- `bare_jrnl.tex`:
  `Definition 4.1` (`bare_jrnl.tex:1136-1140`),
  `Lemma 4.2` (`bare_jrnl.tex:1154-1156`).

## Formalization Notes

- None.
-/

public section

open Matrix Set Filter Topology
open scoped InnerProductSpace Manifold TensorProduct Papers.arxiv_2104_00360

namespace Papers.arxiv_2104_00360

section UnstableCriticalPoints

/-- Set $\mathcal{A}_g^*$ of unstable critical points (`Definition 4.1`,
`bare_jrnl.tex:1136-1140`): fixed points $V$ of $h_{\mathrm{SM}}$ whose complexified tangent
differential $Dh_{\mathrm{SM}}(V)$ admits at least one complex eigenvalue $\mu \in \mathbb{C}$
with $\|\mu\| > 1$. -/
@[nolint defsWithUnderscore]
def unstableCriticalPoints {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    Set (SphereConfig (p' + 1) n) :=
  {V | ∃ hfix : hSM M θ hθ V = V,
    ∃ μ : ℂ,
      Module.End.HasEigenvalue ((dhSM_tangent M θ hθ V hfix).toLinearMap.baseChange ℂ) μ ∧
        1 < ‖μ‖}

theorem unstableCriticalPoints_def {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    unstableCriticalPoints (p' := p') M θ hθ =
      {V | ∃ hfix : hSM M θ hθ V = V,
        ∃ μ : ℂ,
          Module.End.HasEigenvalue ((dhSM_tangent M θ hθ V hfix).toLinearMap.baseChange ℂ) μ ∧
            1 < ‖μ‖} := by
  rfl

theorem mem_unstableCriticalPoints_iff {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    V ∈ unstableCriticalPoints M θ hθ ↔
      ∃ hfix : hSM M θ hθ V = V,
        ∃ μ : ℂ,
          Module.End.HasEigenvalue ((dhSM_tangent M θ hθ V hfix).toLinearMap.baseChange ℂ) μ ∧
            1 < ‖μ‖ := by
  rfl

/-- Ambient-dimension-generic unstable fixed-point predicate for `V : SphereConfig p n`:
`p = p' + 1` and the casted configuration lies in `unstableCriticalPoints M θ hθ`. -/
@[nolint defsWithUnderscore]
def IsUnstableCriticalPoint {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) : Prop :=
  ∃ (p' : ℕ) (hp : p = p' + 1), (hp ▸ V : SphereConfig (p' + 1) n) ∈ unstableCriticalPoints M θ hθ

theorem isUnstableCriticalPoint_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig p n) :
    IsUnstableCriticalPoint M θ hθ V =
      ∃ (p' : ℕ) (hp : p = p' + 1),
        (hp ▸ V : SphereConfig (p' + 1) n) ∈ unstableCriticalPoints M θ hθ := by
  rfl

@[simp]
theorem isUnstableCriticalPoint_succ_iff {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    IsUnstableCriticalPoint M θ hθ V ↔ V ∈ unstableCriticalPoints M θ hθ := by
  constructor
  · rintro ⟨q', hp, hmem⟩
    have hq : p' = q' := Nat.succ.inj hp
    subst hq
    simpa using hmem
  · exact fun hmem ↦ ⟨p', rfl, hmem⟩

end UnstableCriticalPoints

section TangentSpaceAlgebra

private lemma tangentConfig_add_val {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    (U + W).1 = U.1 + W.1 := by
  funext j
  let u := (configTangentEquiv V).symm U
  let w := (configTangentEquiv V).symm W
  have huw : U + W = configTangentEquiv V (u + w) := by
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have h1 : (U + W).1 j = (configTangentEquiv V (u + w)).1 j :=
    congrFun (congrArg Subtype.val huw) j
  have h2 := configTangentEquiv_apply_coord V (u + w) j
  have h3 : mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j) ((u + w) j) =
      mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
        ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j) (u j) +
      mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
        ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j) (w j) :=
    (mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j)).map_add (u j) (w j)
  refine h1.trans (h2.trans (h3.trans ?_))
  rw [mfderiv_coe_configTangentEquiv_symm, mfderiv_coe_configTangentEquiv_symm, Pi.add_apply]
  rfl

private lemma tangentConfig_smul_val {p' n : ℕ} (V : SphereConfig (p' + 1) n) (c : ℝ)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    (c • U).1 = c • U.1 := by
  funext j
  let u := (configTangentEquiv V).symm U
  have hcu : c • U = configTangentEquiv V (c • u) := by
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
  have h1 : (c • U).1 j = (configTangentEquiv V (c • u)).1 j :=
    congrFun (congrArg Subtype.val hcu) j
  have h2 := configTangentEquiv_apply_coord V (c • u) j
  have h3 : mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j) ((c • u) j) =
      c • mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
        ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j) (u j) :=
    (mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j)).map_smul c (u j)
  refine h1.trans (h2.trans (h3.trans ?_))
  rw [mfderiv_coe_configTangentEquiv_symm, Pi.smul_apply]
  rfl

private lemma tangentConfig_zero_val {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    (0 : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}).1 = 0 := by
  funext j
  have hz : (0 : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) =
      configTangentEquiv V 0 := (map_zero _).symm
  have h1 : (0 : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}).1 j =
      (configTangentEquiv V 0).1 j := congrFun (congrArg Subtype.val hz) j
  have h2 := configTangentEquiv_apply_coord V 0 j
  have h3 : mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j)
      ((0 : TangentSpace (sphereProdModel p' n) V) j) = 0 :=
    (mfderiv (𝓡 p') 𝓘(ℝ, EuclideanSpace ℝ (Fin (p' + 1)))
      ((↑) : SphereVec (p' + 1) → EuclideanSpace ℝ (Fin (p' + 1))) (V j)).map_zero
  exact h1.trans (h2.trans h3)

private lemma tangentConfig_neg_val {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    (-U).1 = -U.1 := by
  rw [← neg_one_smul ℝ U, tangentConfig_smul_val, neg_one_smul]

private lemma tangentConfig_sub_val {p' n : ℕ} (V : SphereConfig (p' + 1) n)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    (U - W).1 = U.1 - W.1 := by
  rw [sub_eq_add_neg, tangentConfig_add_val, tangentConfig_neg_val, ← sub_eq_add_neg]

private lemma finiteDimensional_tangentConfig {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    FiniteDimensional ℝ {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} := by
  let S := tangentConfigSubmodule V
  have hfinS : FiniteDimensional ℝ S := inferInstance
  let e1 : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} ≃ₗ[ℝ] S :=
    { toFun := fun U ↦ ⟨U.1, (mem_tangentConfigSubmodule_iff V U.1).mpr U.2⟩
      invFun := fun U ↦ ⟨U.1, (mem_tangentConfigSubmodule_iff V U.1).mp U.2⟩
      left_inv := fun U ↦ Subtype.ext rfl
      right_inv := fun U ↦ Subtype.ext rfl
      map_add' := fun U W ↦ Subtype.ext (tangentConfig_add_val V U W)
      map_smul' := fun c U ↦ Subtype.ext (tangentConfig_smul_val V c U) }
  exact e1.symm.finiteDimensional

private lemma finiteDimensional_complex_tangentConfig {p' n : ℕ} (V : SphereConfig (p' + 1) n) :
    FiniteDimensional ℂ
      (ℂ ⊗[ℝ] {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) := by
  have hfin : FiniteDimensional ℝ
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
    finiteDimensional_tangentConfig V
  let b := Module.finBasis ℝ {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}
  exact (b.baseChange ℂ).finiteDimensional_of_finite

private lemma tangentProj_add {p : ℕ} (v x y : EuclideanSpace ℝ (Fin p)) :
    tangentProj v (x + y) = tangentProj v x + tangentProj v y := by
  simp only [tangentProj_apply, inner_add_right, add_smul]
  abel

private lemma tangentProj_smul {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    tangentProj v (c • x) = c • tangentProj v x := by
  simp only [tangentProj_apply, real_inner_smul_right, smul_sub, smul_smul]

private lemma tangentProj_sub {p : ℕ} (v x y : EuclideanSpace ℝ (Fin p)) :
    tangentProj v (x - y) = tangentProj v x - tangentProj v y := by
  simp only [tangentProj_apply, inner_sub_right, sub_smul]
  abel

private lemma tangentProj_eq_self_of_inner_zero {p : ℕ} {v u : EuclideanSpace ℝ (Fin p)}
    (h : ⟪v, u⟫_ℝ = 0) :
    tangentProj v u = u := by
  rw [tangentProj_apply, h, zero_smul, sub_zero]

private lemma inner_tangentProj_right {p : ℕ} {v u : EuclideanSpace ℝ (Fin p)}
    (h : ⟪v, u⟫_ℝ = 0) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪u, tangentProj v x⟫_ℝ = ⟪u, x⟫_ℝ := by
  rw [tangentProj_apply, inner_sub_right, real_inner_smul_right, real_inner_comm v u, h, mul_zero,
    sub_zero]

private lemma inner_tangentProj_left {p : ℕ} {v w : EuclideanSpace ℝ (Fin p)}
    (h : ⟪v, w⟫_ℝ = 0) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪tangentProj v x, w⟫_ℝ = ⟪x, w⟫_ℝ := by
  rw [real_inner_comm, inner_tangentProj_right h, real_inner_comm]

/-- Symmetric tangent inner product $\sum_{j=0}^{n-1} \langle U_j, W_j \rangle_{\mathbb{R}}$ on
`{U // IsTangentConfig V U}`. -/
@[nolint defsWithUnderscore]
noncomputable def tangInner {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) : ℝ :=
  ∑ j : Fin n, ⟪U.1 j, W.1 j⟫_ℝ

theorem tangInner_def {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U W = ∑ j : Fin n, ⟪U.1 j, W.1 j⟫_ℝ := by
  rfl

theorem tangInner_comm {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U W = tangInner W U := by
  simp only [tangInner_def]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_comm (W.1 j) (U.1 j)

theorem tangInner_add_left {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U₁ U₂ W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner (U₁ + U₂) W = tangInner U₁ W + tangInner U₂ W := by
  simp only [tangInner_def, tangentConfig_add_val, Pi.add_apply, inner_add_left,
    Finset.sum_add_distrib]

theorem tangInner_add_right {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W₁ W₂ : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (W₁ + W₂) = tangInner U W₁ + tangInner U W₂ := by
  rw [tangInner_comm, tangInner_add_left, tangInner_comm U W₁, tangInner_comm U W₂]

theorem tangInner_sub_left {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U₁ U₂ W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner (U₁ - U₂) W = tangInner U₁ W - tangInner U₂ W := by
  simp only [tangInner_def, tangentConfig_sub_val, Pi.sub_apply, inner_sub_left,
    Finset.sum_sub_distrib]

theorem tangInner_sub_right {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W₁ W₂ : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (W₁ - W₂) = tangInner U W₁ - tangInner U W₂ := by
  rw [tangInner_comm, tangInner_sub_left, tangInner_comm U W₁, tangInner_comm U W₂]

theorem tangInner_smul_left {p' n : ℕ} {V : SphereConfig (p' + 1) n} (c : ℝ)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner (c • U) W = c * tangInner U W := by
  simp only [tangInner_def, tangentConfig_smul_val, Pi.smul_apply, real_inner_smul_left,
    Finset.mul_sum]

theorem tangInner_smul_right {p' n : ℕ} {V : SphereConfig (p' + 1) n} (c : ℝ)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (c • W) = c * tangInner U W := by
  rw [tangInner_comm, tangInner_smul_left, tangInner_comm]

theorem tangInner_neg_left {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner (-U) W = -tangInner U W := by
  rw [← neg_one_smul ℝ U, tangInner_smul_left, neg_one_mul]

theorem tangInner_neg_right {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (-W) = -tangInner U W := by
  rw [tangInner_comm, tangInner_neg_left, tangInner_comm]

theorem tangInner_zero_left {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner 0 W = 0 := by
  simp [tangInner_def, tangentConfig_zero_val]

theorem tangInner_zero_right {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U 0 = 0 := by
  rw [tangInner_comm, tangInner_zero_left]

theorem tangInner_self_nonneg {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    0 ≤ tangInner U U := by
  rw [tangInner_def]
  exact Finset.sum_nonneg fun j _ ↦ real_inner_self_nonneg

theorem tangInner_self_eq_zero_iff {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U U = 0 ↔ U = 0 := by
  rw [tangInner_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ real_inner_self_nonneg)]
  constructor
  · intro h
    apply Subtype.ext
    rw [tangentConfig_zero_val]
    funext j
    exact inner_self_eq_zero.mp (h j (Finset.mem_univ j))
  · rintro rfl j _
    rw [tangentConfig_zero_val]
    simp

end TangentSpaceAlgebra

section TangentHessianAndSplitting

/-- Tangent-space Riemannian Hessian linear operator $H_*$ on `{U // IsTangentConfig V U}`,
acting at coordinate $j$ by
$P_{V_j^\perp}(\sum_l M_{j,l} U_l - \langle V_j, g_j(V) \rangle U_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def tangentHessOp {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : SphereConfig (p' + 1) n) :
    {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  toFun U :=
    ⟨fun j ↦ tangentProj (V j : EuclideanSpace ℝ (Fin (p' + 1)))
      ((∑ l : Fin n, M j l • U.1 l) -
        ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ • U.1 j),
      by
        rw [isTangentConfig_def]
        intro j
        exact inner_tangentProj _⟩
  map_add' U W := by
    apply Subtype.ext
    funext j
    simp only [tangentConfig_add_val, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [← sub_add_sub_comm, tangentProj_add]
  map_smul' c U := by
    apply Subtype.ext
    funext j
    simp only [RingHom.id_apply, tangentConfig_smul_val, Pi.smul_apply]
    have hsum : (∑ l : Fin n, M j l • (c • U.1 l)) = c • ∑ l : Fin n, M j l • U.1 l := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _
    rw [hsum, smul_comm _ c (U.1 j), ← smul_sub, tangentProj_smul]

@[simp]
theorem tangentHessOp_apply_coord {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) (j : Fin n) :
    (tangentHessOp M V U).1 j =
      tangentProj (V j : EuclideanSpace ℝ (Fin (p' + 1)))
        ((∑ l : Fin n, M j l • U.1 l) -
          ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ • U.1 j) := by
  rfl

theorem tangInner_tangentHessOp {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : SphereConfig (p' + 1) n)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (tangentHessOp M V W) =
      ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U.1 j, W.1 l⟫_ℝ -
        ∑ j : Fin n,
          ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ *
            ⟪U.1 j, W.1 j⟫_ℝ := by
  rw [tangInner_def]
  have hcoord : ∀ j : Fin n, ⟪U.1 j, (tangentHessOp M V W).1 j⟫_ℝ =
      (∑ l : Fin n, M j l * ⟪U.1 j, W.1 l⟫_ℝ) -
        ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ *
          ⟪U.1 j, W.1 j⟫_ℝ := fun j ↦ by
    have hUj : ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), U.1 j⟫_ℝ = 0 :=
      (isTangentConfig_def V U.1).mp U.2 j
    rw [tangentHessOp_apply_coord, inner_tangentProj_right hUj, inner_sub_right, inner_sum,
      real_inner_smul_right]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ real_inner_smul_right _ _ _
  simp_rw [hcoord, Finset.sum_sub_distrib]

/-- Quadratic form identity: `tangInner U (tangentHessOp M V U) = hessianQuad M V U.1`. -/
theorem tangInner_tangentHessOp_self {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (tangentHessOp M V U) = hessianQuad M V U.1 := by
  rw [tangInner_tangentHessOp, hessianQuad_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

/-- Symmetry of `tangentHessOp M V` under `tangInner` whenever `M.IsSymm`. -/
theorem tangentHessOp_symm {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM_symm : M.IsSymm)
    (V : SphereConfig (p' + 1) n)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (tangentHessOp M V W) = tangInner (tangentHessOp M V U) W := by
  rw [tangInner_comm (tangentHessOp M V U) W, tangInner_tangentHessOp, tangInner_tangentHessOp]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hM_symm.apply l j, real_inner_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (W.1 j) (U.1 j)]

/-- Gauss–Seidel normalization denominator $y_j$ at configuration $V$:
`‖V_j - θ_j ∑_{l ≠ j} M_{j,l} V_l‖`. -/
@[nolint defsWithUnderscore]
noncomputable def gsCritDenom {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n) (j : Fin n) : ℝ :=
  ‖(V j : EuclideanSpace ℝ (Fin (p' + 1))) -
    θ j • ∑ l : Fin n with l ≠ j, M j l • (V l : EuclideanSpace ℝ (Fin (p' + 1)))‖

theorem gsCritDenom_def {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n) (j : Fin n) :
    gsCritDenom M θ V j =
      ‖(V j : EuclideanSpace ℝ (Fin (p' + 1))) -
        θ j • ∑ l : Fin n with l ≠ j, M j l • (V l : EuclideanSpace ℝ (Fin (p' + 1)))‖ := by
  rfl

theorem gsCritDenom_pos' {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {j : Fin n} (hθj : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) :
    0 < gsCritDenom M θ V j :=
  gsCritDenom_pos hθj V

theorem gsCritDenom_eq_sub_inner' {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ} {j : Fin n}
    (hθj : 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    gsCritDenom M θ Vstar j =
      1 - θ j * ⟪(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs Vstar) j⟫_ℝ :=
  gsCritDenom_eq_sub_inner hM_diag hθj hcrit

/-- Lower-triangular Gauss–Seidel splitting operator $M_{\mathrm{gs}}$ on tangent configurations:
`(gsSplitM M θ V U)_j = (y_j / θ_j) U_j + P_{V_j^\perp}(\sum_{l < j} M_{j,l} U_l)`. -/
@[nolint defsWithUnderscore]
noncomputable def gsSplitM {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n) :
    {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  toFun U :=
    ⟨fun j ↦ (gsCritDenom M θ V j / θ j) • U.1 j +
        tangentProj (V j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with l < j, M j l • U.1 l),
      by
        rw [isTangentConfig_def]
        intro j
        rw [inner_add_right, real_inner_smul_right, (isTangentConfig_def V U.1).mp U.2 j,
          mul_zero, zero_add, inner_tangentProj]⟩
  map_add' U W := by
    apply Subtype.ext
    funext j
    simp only [tangentConfig_add_val, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      tangentProj_add]
    abel
  map_smul' c U := by
    apply Subtype.ext
    funext j
    simp only [RingHom.id_apply, tangentConfig_smul_val, Pi.smul_apply]
    have hsum : (∑ l : Fin n with l < j, M j l • (c • U.1 l)) =
        c • ∑ l : Fin n with l < j, M j l • U.1 l := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _
    rw [hsum, tangentProj_smul, smul_add, smul_comm _ c (U.1 j)]

@[simp]
theorem gsSplitM_apply_coord {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) (j : Fin n) :
    (gsSplitM M θ V U).1 j =
      (gsCritDenom M θ V j / θ j) • U.1 j +
        tangentProj (V j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with l < j, M j l • U.1 l) := by
  rfl

/-- Upper-triangular Gauss–Seidel splitting operator $N_{\mathrm{gs}}$ on tangent configurations:
`(gsSplitN M θ V U)_j = θ_j^{-1} U_j - P_{V_j^\perp}(\sum_{l > j} M_{j,l} U_l)`. -/
@[nolint defsWithUnderscore]
noncomputable def gsSplitN {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n) :
    {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  toFun U :=
    ⟨fun j ↦ (θ j)⁻¹ • U.1 j -
        tangentProj (V j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with j < l, M j l • U.1 l),
      by
        rw [isTangentConfig_def]
        intro j
        rw [inner_sub_right, real_inner_smul_right, (isTangentConfig_def V U.1).mp U.2 j,
          mul_zero, zero_sub, inner_tangentProj, neg_zero]⟩
  map_add' U W := by
    apply Subtype.ext
    funext j
    simp only [tangentConfig_add_val, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      tangentProj_add]
    abel
  map_smul' c U := by
    apply Subtype.ext
    funext j
    simp only [RingHom.id_apply, tangentConfig_smul_val, Pi.smul_apply]
    have hsum : (∑ l : Fin n with j < l, M j l • (c • U.1 l)) =
        c • ∑ l : Fin n with j < l, M j l • U.1 l := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _
    rw [hsum, tangentProj_smul, smul_sub, smul_comm _ c (U.1 j)]

@[simp]
theorem gsSplitN_apply_coord {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) (j : Fin n) :
    (gsSplitN M θ V U).1 j =
      (θ j)⁻¹ • U.1 j -
        tangentProj (V j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with j < l, M j l • U.1 l) := by
  rfl

/-- Positive diagonal operator $Q = M_{\mathrm{gs}}^\top + N_{\mathrm{gs}}$ on tangent
configurations: `(gsDiagQ M θ V U)_j = ((1 + y_j) / θ_j) • U_j`. -/
@[nolint defsWithUnderscore]
noncomputable def gsDiagQ {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n) :
    {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} where
  toFun U :=
    ⟨fun j ↦ ((1 + gsCritDenom M θ V j) / θ j) • U.1 j, by
      rw [isTangentConfig_def]
      intro j
      rw [real_inner_smul_right, (isTangentConfig_def V U.1).mp U.2 j, mul_zero]⟩
  map_add' U W := by
    apply Subtype.ext
    funext j
    simp only [tangentConfig_add_val, Pi.add_apply, smul_add]
  map_smul' c U := by
    apply Subtype.ext
    funext j
    simp only [RingHom.id_apply, tangentConfig_smul_val, Pi.smul_apply, smul_comm _ c (U.1 j)]

@[simp]
theorem gsDiagQ_apply_coord {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) (j : Fin n) :
    (gsDiagQ M θ V U).1 j = ((1 + gsCritDenom M θ V j) / θ j) • U.1 j := by
  rfl

/-- Tangent differential `dhSM_tangent M θ hθ V hfix` transported to an `ℝ`-linear endomorphism
of `{U // IsTangentConfig V U}` via `configTangentEquiv V`. -/
@[nolint defsWithUnderscore]
noncomputable def dhSMTangentOp {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V) :
    {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} :=
  (configTangentEquiv V).toLinearMap.comp
    ((dhSM_tangent M θ hθ V hfix).toLinearMap.comp (configTangentEquiv V).symm.toLinearMap)

theorem dhSMTangentOp_apply {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    dhSMTangentOp M θ hθ V hfix U =
      configTangentEquiv V (dhSM_tangent M θ hθ V hfix ((configTangentEquiv V).symm U)) := by
  rfl

/-- Exact Gauss–Seidel linear equation $M_{\mathrm{gs}} (T U) = N_{\mathrm{gs}} U$ at any
critical point `V*`. -/
theorem gsSplitM_dhSMTangentOp {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}) :
    let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
    gsSplitM M θ Vstar (dhSMTangentOp M θ hθ Vstar hfix U) = gsSplitN M θ Vstar U := by
  intro hfix
  let W := dhSMTangentOp M θ hθ Vstar hfix U
  apply Subtype.ext
  funext j
  have hrec := coe_configTangentEquiv_dhSM_tangent_symm_apply hθ hcrit U j
  change W.1 j = (gsCritDenom M θ Vstar j)⁻¹ •
    tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
      (U.1 j - θ j • (∑ l : Fin n with l < j, M j l • W.1 l +
        ∑ l : Fin n with j < l, M j l • U.1 l)) at hrec
  have hy_pos : 0 < gsCritDenom M θ Vstar j := gsCritDenom_pos' (hθ j) Vstar
  have hθ_pos : 0 < θ j := (hθ j).1
  have hscaled : (gsCritDenom M θ Vstar j / θ j) • W.1 j =
      (θ j)⁻¹ • tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
        (U.1 j - θ j • (∑ l : Fin n with l < j, M j l • W.1 l +
          ∑ l : Fin n with j < l, M j l • U.1 l)) := by
    rw [hrec, smul_smul]
    congr 1
    field_simp [hy_pos.ne', hθ_pos.ne']
  have hU_proj : tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) (U.1 j) = U.1 j :=
    tangentProj_eq_self_of_inner_zero ((isTangentConfig_def Vstar U.1).mp U.2 j)
  rw [tangentProj_sub, tangentProj_smul, tangentProj_add, hU_proj, smul_sub, smul_smul,
    inv_mul_cancel₀ hθ_pos.ne', one_smul] at hscaled
  rw [gsSplitM_apply_coord, gsSplitN_apply_coord]
  change (gsCritDenom M θ Vstar j / θ j) • W.1 j +
      tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
        (∑ l : Fin n with l < j, M j l • W.1 l) =
      (θ j)⁻¹ • U.1 j -
      tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
        (∑ l : Fin n with j < l, M j l • U.1 l)
  rw [hscaled]
  abel

/-- Splitting difference identity $M_{\mathrm{gs}} - N_{\mathrm{gs}} = H_*$ at any critical
point `V*` when `M` has zero diagonal. -/
theorem gsSplitM_sub_gsSplitN {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}) :
    gsSplitM M θ Vstar U - gsSplitN M θ Vstar U = tangentHessOp M Vstar U := by
  apply Subtype.ext
  funext j
  rw [tangentConfig_sub_val, Pi.sub_apply, gsSplitM_apply_coord, gsSplitN_apply_coord,
    tangentHessOp_apply_coord]
  have hy_eq := gsCritDenom_eq_sub_inner' hM_diag (hθ j) hcrit
  have hθ_ne : θ j ≠ 0 := (hθ j).1.ne'
  have hcoeff : gsCritDenom M θ Vstar j / θ j - (θ j)⁻¹ =
      -⟪(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs Vstar) j⟫_ℝ := by
    rw [hy_eq]
    field_simp [hθ_ne]
    ring
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) =
      Finset.univ.erase j := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.elim ne_of_lt ne_of_gt, trivial⟩, fun h ↦ lt_or_gt_of_ne h.1⟩
  have hsum_all : (∑ l : Fin n with l < j, M j l • U.1 l) +
      (∑ l : Fin n with j < l, M j l • U.1 l) = ∑ l : Fin n, M j l • U.1 l := by
    rw [← Finset.sum_union hdisj, hunion]
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    have hlj : l = j := by
      by_contra hne
      exact hl (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩)
    subst hlj
    rw [hM_diag l, zero_smul]
  have hU_proj : tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1))) (U.1 j) = U.1 j :=
    tangentProj_eq_self_of_inner_zero ((isTangentConfig_def Vstar U.1).mp U.2 j)
  have hdiff : ((gsCritDenom M θ Vstar j / θ j) • U.1 j +
        tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with l < j, M j l • U.1 l)) -
      ((θ j)⁻¹ • U.1 j -
        tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with j < l, M j l • U.1 l)) =
      (gsCritDenom M θ Vstar j / θ j - (θ j)⁻¹) • U.1 j +
        (tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
          (∑ l : Fin n with l < j, M j l • U.1 l) +
          tangentProj (Vstar j : EuclideanSpace ℝ (Fin (p' + 1)))
            (∑ l : Fin n with j < l, M j l • U.1 l)) := by
    rw [sub_smul]
    abel
  rw [hdiff, hcoeff, ← tangentProj_add, hsum_all, neg_smul, tangentProj_sub,
    tangentProj_smul, hU_proj]
  abel

/-- Symmetrized splitting identity $M_{\mathrm{gs}}^\top + N_{\mathrm{gs}} = Q$:
for symmetric `M`, `tangInner (gsSplitM U) W + tangInner U (gsSplitN W) = tangInner U (gsDiagQ W)`.
-/
theorem tangInner_gsSplitM_add_gsSplitN {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (θ : Fin n → ℝ) (V : SphereConfig (p' + 1) n)
    (U W : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner (gsSplitM M θ V U) W + tangInner U (gsSplitN M θ V W) =
      tangInner U (gsDiagQ M θ V W) := by
  have hM_coord : ∀ j : Fin n, ⟪(gsSplitM M θ V U).1 j, W.1 j⟫_ℝ =
      (gsCritDenom M θ V j / θ j) * ⟪U.1 j, W.1 j⟫_ℝ +
        ∑ l : Fin n with l < j, M j l * ⟪U.1 l, W.1 j⟫_ℝ := fun j ↦ by
    have hWj : ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), W.1 j⟫_ℝ = 0 :=
      (isTangentConfig_def V W.1).mp W.2 j
    rw [gsSplitM_apply_coord, inner_add_left, real_inner_smul_left,
      inner_tangentProj_left hWj, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ real_inner_smul_left _ _ _
  have hN_coord : ∀ j : Fin n, ⟪U.1 j, (gsSplitN M θ V W).1 j⟫_ℝ =
      (θ j)⁻¹ * ⟪U.1 j, W.1 j⟫_ℝ -
        ∑ l : Fin n with j < l, M j l * ⟪U.1 j, W.1 l⟫_ℝ := fun j ↦ by
    have hUj : ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), U.1 j⟫_ℝ = 0 :=
      (isTangentConfig_def V U.1).mp U.2 j
    rw [gsSplitN_apply_coord, inner_sub_right, real_inner_smul_right,
      inner_tangentProj_right hUj, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ real_inner_smul_right _ _ _
  have hoff : (∑ j : Fin n, ∑ l : Fin n with l < j, M j l * ⟪U.1 l, W.1 j⟫_ℝ) =
      ∑ j : Fin n, ∑ l : Fin n with j < l, M j l * ⟪U.1 j, W.1 l⟫_ℝ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hM_symm.apply l j, real_inner_comm]
  rw [tangInner_def, tangInner_def, tangInner_def]
  simp_rw [hM_coord, hN_coord, Finset.sum_add_distrib, Finset.sum_sub_distrib, hoff]
  have hdiag : (∑ j : Fin n, (gsCritDenom M θ V j / θ j) * ⟪U.1 j, W.1 j⟫_ℝ) +
      (∑ j : Fin n, (θ j)⁻¹ * ⟪U.1 j, W.1 j⟫_ℝ) =
      ∑ j : Fin n, ⟪U.1 j, (gsDiagQ M θ V W).1 j⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gsDiagQ_apply_coord, real_inner_smul_right, ← add_mul, div_eq_mul_inv, add_div,
      div_eq_mul_inv, div_eq_mul_inv, one_mul, add_comm]
  linarith

theorem tangInner_gsDiagQ_eq {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (gsDiagQ M θ V U) =
      ∑ j : Fin n, ((1 + gsCritDenom M θ V j) / θ j) * ‖U.1 j‖ ^ 2 := by
  rw [tangInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gsDiagQ_apply_coord, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem tangInner_gsDiagQ_nonneg {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    0 ≤ tangInner U (gsDiagQ M θ V U) := by
  rw [tangInner_gsDiagQ_eq]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
  exact div_nonneg (by linarith [gsCritDenom_pos' (hθ j) V]) (hθ j).1.le

theorem tangInner_gsDiagQ_eq_zero_iff {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner U (gsDiagQ M θ V U) = 0 ↔ U = 0 := by
  rw [tangInner_gsDiagQ_eq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (div_nonneg (by linarith [gsCritDenom_pos' (hθ j) V]) (hθ j).1.le) (sq_nonneg _))]
  constructor
  · intro h
    apply Subtype.ext
    rw [tangentConfig_zero_val]
    funext j
    have hcoeff : 0 < (1 + gsCritDenom M θ V j) / θ j :=
      div_pos (by linarith [gsCritDenom_pos' (hθ j) V]) (hθ j).1
    have hsq : ‖U.1 j‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (h j (Finset.mem_univ j))).resolve_left hcoeff.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl j _
    rw [tangentConfig_zero_val, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero]

theorem tangInner_gsDiagQ_pos {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n)
    {U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}} (hU : U ≠ 0) :
    0 < tangInner U (gsDiagQ M θ V U) :=
  lt_of_le_of_ne (tangInner_gsDiagQ_nonneg hθ V U)
    (fun h ↦ hU ((tangInner_gsDiagQ_eq_zero_iff hθ V U).mp h.symm))

/-- **Real Gauss–Seidel Lyapunov identity** at a critical point `V*`:
`⟨T U, H_* (T U)⟩ - ⟨U, H_* U⟩ = - ⟨T U - U, Q (T U - U)⟩ ≤ 0`. -/
theorem dhSMTangentOp_lyapunov {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}) :
    let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
    let W := dhSMTangentOp M θ hθ Vstar hfix U
    tangInner W (tangentHessOp M Vstar W) - tangInner U (tangentHessOp M Vstar U) =
      -tangInner (W - U) (gsDiagQ M θ Vstar (W - U)) := by
  intro hfix W
  have hQ := tangInner_gsSplitM_add_gsSplitN hM_symm θ Vstar (W - U) (W - U)
  have hMW : gsSplitM M θ Vstar W = gsSplitN M θ Vstar U := gsSplitM_dhSMTangentOp hθ hcrit U
  have hMsub : gsSplitM M θ Vstar (W - U) = -tangentHessOp M Vstar U := by
    rw [map_sub, hMW, ← neg_sub, gsSplitM_sub_gsSplitN hM_diag hθ hcrit U]
  have hNsub : gsSplitN M θ Vstar (W - U) = -tangentHessOp M Vstar W := by
    rw [map_sub, ← hMW, ← neg_sub, gsSplitM_sub_gsSplitN hM_diag hθ hcrit W]
  rw [hMsub, hNsub, tangInner_neg_left, tangInner_neg_right, tangInner_sub_left,
    tangInner_sub_right, tangInner_comm (tangentHessOp M Vstar U) U,
    ← tangentHessOp_symm hM_symm Vstar U W] at hQ
  linarith

/-- Negated Lyapunov identity:
`⟨T U, (-H_*) (T U)⟩ - ⟨U, (-H_*) U⟩ = ⟨T U - U, Q (T U - U)⟩ ≥ 0`. -/
theorem dhSMTangentOp_neg_lyapunov {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}) :
    let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
    let W := dhSMTangentOp M θ hθ Vstar hfix U
    tangInner W (-tangentHessOp M Vstar W) - tangInner U (-tangentHessOp M Vstar U) =
      tangInner (W - U) (gsDiagQ M θ Vstar (W - U)) := by
  intro hfix W
  have h := dhSMTangentOp_lyapunov hM_symm hM_diag hθ hcrit U
  rw [tangInner_neg_right, tangInner_neg_right]
  linarith

/-- Monotonic decrease of `tangInner U (tangentHessOp M V* U)` along iterates of
`dhSMTangentOp`. -/
theorem dhSMTangentOp_iterate_le {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}) (k : ℕ) :
    let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
    let T := dhSMTangentOp M θ hθ Vstar hfix
    tangInner ((T ^ k) U) (tangentHessOp M Vstar ((T ^ k) U)) ≤
      tangInner U (tangentHessOp M Vstar U) := by
  intro hfix T
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := dhSMTangentOp_lyapunov hM_symm hM_diag hθ hcrit ((T ^ k) U)
    have hnn := tangInner_gsDiagQ_nonneg hθ Vstar (T ((T ^ k) U) - (T ^ k) U)
    have hpow : (T ^ (k + 1)) U = T ((T ^ k) U) := by
      rw [Module.End.iterate_succ', LinearMap.comp_apply]
    rw [hpow]
    linarith

end TangentHessianAndSplitting

section SpectralObstructions

private lemma hasEigenvalue_conj_iff {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (f : Module.End R M) (μ : R) :
    Module.End.HasEigenvalue f μ ↔
      Module.End.HasEigenvalue (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) μ := by
  constructor
  · intro hf
    obtain ⟨v, hv⟩ := hf.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e v) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rw [hv.apply_eq_smul, map_smul]
    · exact fun h ↦ hv.2 (e.injective (h.trans (map_zero e).symm))
  · intro hg
    obtain ⟨w, hw⟩ := hg.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm w) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      have hw' := hw.apply_eq_smul
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hw'
      have h2 := congrArg e.symm hw'
      rw [e.symm_apply_apply, map_smul] at h2
      exact h2
    · exact fun h ↦ hw.2 (e.symm.injective (h.trans (map_zero e.symm).symm))

private lemma hasEigenvalue_baseChange_dhSM_iff {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ)
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    (V : SphereConfig (p' + 1) n) (hfix : hSM M θ hθ V = V) (μ : ℂ) :
    Module.End.HasEigenvalue ((dhSM_tangent M θ hθ V hfix).toLinearMap.baseChange ℂ) μ ↔
      Module.End.HasEigenvalue ((dhSMTangentOp M θ hθ V hfix).baseChange ℂ) μ := by
  let e := (configTangentEquiv V).toLinearEquiv.baseChange ℝ ℂ _ _
  have hcomp : ((dhSMTangentOp M θ hθ V hfix).baseChange ℂ) =
      e.toLinearMap.comp
        (((dhSM_tangent M θ hθ V hfix).toLinearMap.baseChange ℂ).comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c w =>
      simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.baseChange_symm_tmul, LinearEquiv.baseChange_tmul, e]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hcomp]
  exact hasEigenvalue_conj_iff e _ μ

private lemma pairForm_rotation_identity {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (A : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U})
    (a b : ℝ)
    (u v : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    tangInner (a • u - b • v) (A (a • u - b • v)) +
        tangInner (a • v + b • u) (A (a • v + b • u)) =
      (a ^ 2 + b ^ 2) * (tangInner u (A u) + tangInner v (A v)) := by
  simp only [map_sub, map_add, map_smul, tangInner_sub_left, tangInner_sub_right,
    tangInner_add_left, tangInner_add_right, tangInner_smul_left, tangInner_smul_right]
  ring

/-- **No non-`1` unit-circle eigenvalues**: if `μ : ℂ` with `‖μ‖ = 1` is an eigenvalue of the
complexified differential `(dhSMTangentOp M θ hθ V* hfix).baseChange ℂ`, then `μ = 1`. -/
theorem dhSMTangentOp_no_unit_circle_eigenvalue_ne_one {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) {μ : ℂ}
    (hμ_eig : Module.End.HasEigenvalue
      ((dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit)).baseChange ℂ) μ)
    (hμ_norm : ‖μ‖ = 1) :
    μ = 1 := by
  by_contra hne
  let E := {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}
  let hfix := hSM_fix_of_isCriticalPoint hθ hcrit
  let T := dhSMTangentOp M θ hθ Vstar hfix
  obtain ⟨z, hz⟩ := hμ_eig.exists_hasEigenvector
  let u : E := TauCeti.realPart E z
  let v : E := TauCeti.imaginaryPart E z
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hz.2 (TauCeti.complexification_ext
      (hzero.1.trans (map_zero _).symm) (hzero.2.trans (map_zero _).symm))
  have hz_eq := hz.apply_eq_smul
  have hTu : T u = μ.re • u - μ.im • v := by
    rw [← TauCeti.realPart_baseChange T z, hz_eq, TauCeti.realPart_smul]
  have hTv : T v = μ.re • v + μ.im • u := by
    rw [← TauCeti.imaginaryPart_baseChange T z, hz_eq, TauCeti.imaginaryPart_smul]
  have hH_rot : tangInner (T u) (tangentHessOp M Vstar (T u)) +
      tangInner (T v) (tangentHessOp M Vstar (T v)) =
      tangInner u (tangentHessOp M Vstar u) + tangInner v (tangentHessOp M Vstar v) := by
    rw [hTu, hTv, pairForm_rotation_identity]
    have hnormSq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
      have h1 : μ.re ^ 2 + μ.im ^ 2 = Complex.normSq μ := by
        rw [Complex.normSq_apply]; ring
      rw [h1, Complex.normSq_eq_norm_sq, hμ_norm, one_pow]
    rw [hnormSq, one_mul]
  have hLya_u := dhSMTangentOp_lyapunov hM_symm hM_diag hθ hcrit u
  have hLya_v := dhSMTangentOp_lyapunov hM_symm hM_diag hθ hcrit v
  have hQ_zero : tangInner (T u - u) (gsDiagQ M θ Vstar (T u - u)) +
      tangInner (T v - v) (gsDiagQ M θ Vstar (T v - v)) = 0 := by
    change tangInner (T u) (tangentHessOp M Vstar (T u)) -
        tangInner u (tangentHessOp M Vstar u) = _ at hLya_u
    change tangInner (T v) (tangentHessOp M Vstar (T v)) -
        tangInner v (tangentHessOp M Vstar v) = _ at hLya_v
    linarith
  have hTu_sub : T u - u = (μ.re - 1) • u - μ.im • v := by
    rw [hTu, sub_smul, one_smul]; abel
  have hTv_sub : T v - v = (μ.re - 1) • v + μ.im • u := by
    rw [hTv, sub_smul, one_smul]; abel
  have hQ_rot : tangInner (T u - u) (gsDiagQ M θ Vstar (T u - u)) +
      tangInner (T v - v) (gsDiagQ M θ Vstar (T v - v)) =
      ((μ.re - 1) ^ 2 + μ.im ^ 2) *
        (tangInner u (gsDiagQ M θ Vstar u) + tangInner v (gsDiagQ M θ Vstar v)) := by
    rw [hTu_sub, hTv_sub, pairForm_rotation_identity]
  have hdist_pos : 0 < (μ.re - 1) ^ 2 + μ.im ^ 2 := by
    have h1 : (μ.re - 1) ^ 2 + μ.im ^ 2 = Complex.normSq (μ - 1) := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        sub_zero]
      ring
    rw [h1, Complex.normSq_pos]
    exact sub_ne_zero.mpr hne
  have hQ_pos : 0 < tangInner u (gsDiagQ M θ Vstar u) + tangInner v (gsDiagQ M θ Vstar v) := by
    rcases huv_ne with hu | hv
    · linarith [tangInner_gsDiagQ_pos hθ Vstar hu, tangInner_gsDiagQ_nonneg hθ Vstar v]
    · linarith [tangInner_gsDiagQ_nonneg hθ Vstar u, tangInner_gsDiagQ_pos hθ Vstar hv]
  have hprod_pos : 0 < ((μ.re - 1) ^ 2 + μ.im ^ 2) *
      (tangInner u (gsDiagQ M θ Vstar u) + tangInner v (gsDiagQ M θ Vstar v)) :=
    mul_pos hdist_pos hQ_pos
  linarith

/-- Any `1`-eigenvector of `dhSMTangentOp` lies in the kernel of `tangentHessOp`. -/
theorem dhSMTangentOp_fixed_hessian_zero {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    {U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}}
    (hfixU : dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit) U = U) :
    tangentHessOp M Vstar U = 0 := by
  rw [← gsSplitM_sub_gsSplitN hM_diag hθ hcrit U, ← gsSplitM_dhSMTangentOp hθ hcrit U, hfixU,
    sub_self]

/-- No nontrivial Jordan block of size `≥ 2` at eigenvalue `1`:
if `T V - V = U` and `T U = U`, then `U = 0`. -/
theorem dhSMTangentOp_jordan_step_zero {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar)
    {V U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}}
    (hV : dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit) V - V = U)
    (hU : dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit) U = U) :
    U = 0 := by
  have hTV : dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit) V = V + U :=
    eq_add_of_sub_eq' hV
  have hMU : gsSplitM M θ Vstar U = -tangentHessOp M Vstar V := by
    have h1 := gsSplitM_dhSMTangentOp hθ hcrit V
    dsimp only at h1
    rw [hTV, map_add] at h1
    have h2 := gsSplitM_sub_gsSplitN hM_diag hθ hcrit V
    calc gsSplitM M θ Vstar U
        = gsSplitN M θ Vstar V - gsSplitM M θ Vstar V := eq_sub_of_add_eq' h1
      _ = -(gsSplitM M θ Vstar V - gsSplitN M θ Vstar V) := by abel
      _ = -tangentHessOp M Vstar V := by rw [h2]
  have hHU_zero : tangentHessOp M Vstar U = 0 :=
    dhSMTangentOp_fixed_hessian_zero hM_diag hθ hcrit hU
  have hUMU : tangInner U (gsSplitM M θ Vstar U) = 0 := by
    rw [hMU, tangInner_neg_right, tangentHessOp_symm hM_symm Vstar U V, hHU_zero,
      tangInner_zero_left, neg_zero]
  have hNU : gsSplitN M θ Vstar U = gsSplitM M θ Vstar U := by
    rw [← gsSplitM_dhSMTangentOp hθ hcrit U, hU]
  have hUQU : tangInner U (gsDiagQ M θ Vstar U) = 0 := by
    rw [← tangInner_gsSplitM_add_gsSplitN hM_symm θ Vstar U U, hNU,
      tangInner_comm (gsSplitM M θ Vstar U) U, hUMU, add_zero]
  exact (tangInner_gsDiagQ_eq_zero_iff hθ Vstar U).mp hUQU

private lemma dhSMTangentOp_pow_sub_id_ker {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    ∀ (k : ℕ) (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}),
      ((dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit) - 1) ^ (k + 1)) U = 0 →
      (dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit) - 1) U = 0 := by
  let T := dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit)
  intro k
  induction k with
  | zero =>
    intro U hU
    simpa only [zero_add, pow_one] using hU
  | succ k ih =>
    intro U hU
    let V := ((T - 1) ^ k) U
    let W := (T - 1) V
    have hV_eq : T V - V = W := by
      change T V - V = (T - 1) V
      rfl
    have hW_step : (T - 1) W = 0 := by
      dsimp only [W, V]
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp] at hU
      exact hU
    have hTW : T W = W := sub_eq_zero.mp hW_step
    have hW_zero : W = 0 := dhSMTangentOp_jordan_step_zero hM_symm hM_diag hθ hcrit hV_eq hTW
    have hk1 : ((T - 1) ^ (k + 1)) U = 0 := by
      dsimp only [W, V] at hW_zero
      rw [pow_succ', mul_apply_eq_comp]
      exact hW_zero
    exact ih U hk1

/-- Semisimplicity of `1`: the generalized `1`-eigenspace of the complexified differential equals
the ordinary `1`-eigenspace. -/
theorem dhSMTangentOp_maxGenEigenspace_one {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hcrit : IsCriticalPoint M Vstar) :
    Module.End.maxGenEigenspace
        ((dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit)).baseChange ℂ) 1 =
      Module.End.eigenspace
        ((dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit)).baseChange ℂ) 1 := by
  let E := {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}
  let T := dhSMTangentOp M θ hθ Vstar (hSM_fix_of_isCriticalPoint hθ hcrit)
  refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
  intro z hz
  rw [Module.End.mem_maxGenEigenspace] at hz
  obtain ⟨k, hk⟩ := hz
  rw [Module.End.mem_eigenspace_iff, one_smul]
  rcases k with _ | k
  · simp only [pow_zero, one_apply_eq_self] at hk
    rw [hk, map_zero]
  · have hsub : (T.baseChange ℂ - (1 : ℂ) • (1 : Module.End ℂ (ℂ ⊗[ℝ] E))) =
        (T - 1).baseChange ℂ := by
      rw [one_smul, ← LinearMap.baseChange_one (R := ℝ) (M := E) (A := ℂ),
        ← LinearMap.baseChange_sub]
    rw [hsub, ← LinearMap.baseChange_pow] at hk
    have hre : ((T - 1) ^ (k + 1)) (TauCeti.realPart E z) = 0 := by
      rw [← TauCeti.realPart_baseChange, hk, map_zero]
    have him : ((T - 1) ^ (k + 1)) (TauCeti.imaginaryPart E z) = 0 := by
      rw [← TauCeti.imaginaryPart_baseChange, hk, map_zero]
    have hre1 := dhSMTangentOp_pow_sub_id_ker hM_symm hM_diag hθ hcrit k _ hre
    have him1 := dhSMTangentOp_pow_sub_id_ker hM_symm hM_diag hθ hcrit k _ him
    have hre2 : TauCeti.realPart E ((T.baseChange ℂ) z) = TauCeti.realPart E z := by
      rw [TauCeti.realPart_baseChange]
      exact sub_eq_zero.mp hre1
    have him2 : TauCeti.imaginaryPart E ((T.baseChange ℂ) z) = TauCeti.imaginaryPart E z := by
      rw [TauCeti.imaginaryPart_baseChange]
      exact sub_eq_zero.mp him1
    exact TauCeti.complexification_ext hre2 him2

end SpectralObstructions

section StrictSaddleInstability

private lemma tendsto_choose_mul_pow_sub_nhds_zero (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (Nat.choose k j : ℝ) * r ^ (k - j)) atTop (𝓝 0) := by
  by_cases hrz : r = 0
  · subst hrz
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j + 1, fun k hk ↦ ?_⟩)
    dsimp only
    rw [zero_pow (show k - j ≠ 0 by omega), mul_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hpow : Tendsto (fun k : ℕ ↦ ((r ^ j)⁻¹) * ((k : ℝ) ^ j * r ^ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one j hr0 hr1).const_mul ((r ^ j)⁻¹)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hpow
    filter_upwards [eventually_ge_atTop j] with k hk
    have hch : (Nat.choose k j : ℝ) ≤ (k : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow k j
    have hpow_eq : r ^ (k - j) = (r ^ j)⁻¹ * r ^ k := by
      rw [← mul_inv_cancel_right₀ (pow_ne_zero j hr_pos.ne') (r ^ (k - j)), mul_comm (r ^ (k - j)),
        ← pow_add, Nat.add_sub_of_le hk, mul_comm]
    rw [hpow_eq]
    calc (Nat.choose k j : ℝ) * ((r ^ j)⁻¹ * r ^ k)
        = (r ^ j)⁻¹ * ((Nat.choose k j : ℝ) * r ^ k) := by ring
      _ ≤ (r ^ j)⁻¹ * ((k : ℝ) ^ j * r ^ k) := by
          gcongr

private lemma norm_realPart_smul_le {p' n : ℕ} {V : SphereConfig (p' + 1) n} (c : ℂ)
    (w : ℂ ⊗[ℝ] {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    ‖(TauCeti.realPart _ (c • w)).1‖ ≤
      ‖c‖ * (‖(TauCeti.realPart _ w).1‖ + ‖(TauCeti.imaginaryPart _ w).1‖) := by
  let E := {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}
  have hval : (TauCeti.realPart E (c • w)).1 =
      c.re • (TauCeti.realPart E w).1 - c.im • (TauCeti.imaginaryPart E w).1 := by
    rw [TauCeti.realPart_smul, tangentConfig_sub_val, tangentConfig_smul_val,
      tangentConfig_smul_val]
  rw [hval]
  calc ‖c.re • (TauCeti.realPart E w).1 - c.im • (TauCeti.imaginaryPart E w).1‖
      ≤ ‖c.re • (TauCeti.realPart E w).1‖ + ‖c.im • (TauCeti.imaginaryPart E w).1‖ :=
        norm_sub_le _ _
    _ = |c.re| * ‖(TauCeti.realPart E w).1‖ + |c.im| * ‖(TauCeti.imaginaryPart E w).1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖c‖ * ‖(TauCeti.realPart E w).1‖ + ‖c‖ * ‖(TauCeti.imaginaryPart E w).1‖ := by
        gcongr
        · exact Complex.abs_re_le_norm c
        · exact Complex.abs_im_le_norm c
    _ = ‖c‖ * (‖(TauCeti.realPart E w).1‖ + ‖(TauCeti.imaginaryPart E w).1‖) := by ring

private lemma tendsto_finset_sum_nhds_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_realPart_pow_of_norm_lt_one {p' n : ℕ} {V : SphereConfig (p' + 1) n}
    (T : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U} →ₗ[ℝ]
      {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U})
    {μ : ℂ} (hμ : ‖μ‖ < 1)
    {v : ℂ ⊗[ℝ] {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}}
    (hv : v ∈ Module.End.maxGenEigenspace (T.baseChange ℂ) μ) :
    Tendsto (fun k : ℕ ↦ ‖(TauCeti.realPart _ (((T.baseChange ℂ) ^ k) v)).1‖) atTop (𝓝 0) := by
  let E := {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}
  let Tℂ := T.baseChange ℂ
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨d, hd⟩ := hv
  let S : Module.End ℂ (ℂ ⊗[ℝ] E) := Tℂ - μ • 1
  have hS_pow : ∀ j : ℕ, d ≤ j → (S ^ j) v = 0 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, pow_add, mul_apply_eq_comp, hd, map_zero]
  have hcomm : Commute S (μ • (1 : Module.End ℂ (ℂ ⊗[ℝ] E))) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commute_algebraMap_right μ S
  have hexpr : ∀ k : ℕ, d ≤ k →
      (Tℂ ^ k) v = ∑ j ∈ Finset.range d,
        ((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v) := fun k hk ↦ by
    have hTℂ : Tℂ = S + μ • 1 := by simp only [S, sub_add_cancel]
    have hsplit : (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v)) =
        ∑ j ∈ Finset.range d, ((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v) := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hk)) fun j hj1 hj2 ↦ ?_).symm
      simp only [Finset.mem_range, not_lt] at hj1 hj2
      rw [hS_pow j hj2, smul_zero]
    rw [← hsplit, hTℂ, Commute.add_pow hcomm, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, natCast_apply_eq_smul, smul_pow, one_pow,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
  have hbound : ∀ᶠ k in atTop,
      ‖(TauCeti.realPart E ((Tℂ ^ k) v)).1‖ ≤
        ∑ j ∈ Finset.range d,
          ((Nat.choose k j : ℝ) * ‖μ‖ ^ (k - j)) *
            (‖(TauCeti.realPart E ((S ^ j) v)).1‖ +
              ‖(TauCeti.imaginaryPart E ((S ^ j) v)).1‖) := by
    filter_upwards [eventually_ge_atTop d] with k hk
    rw [hexpr k hk, map_sum]
    have hcoe : (∑ j ∈ Finset.range d,
        TauCeti.realPart E (((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v))).1 =
        ∑ j ∈ Finset.range d,
          (TauCeti.realPart E (((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v))).1 := by
      induction Finset.range d using Finset.induction_on with
      | empty => simp [tangentConfig_zero_val]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, tangentConfig_add_val, ih]
    rw [hcoe]
    calc ‖∑ j ∈ Finset.range d,
          (TauCeti.realPart E (((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v))).1‖
        ≤ ∑ j ∈ Finset.range d,
            ‖(TauCeti.realPart E (((Nat.choose k j : ℂ) * μ ^ (k - j)) • ((S ^ j) v))).1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range d,
            ‖(Nat.choose k j : ℂ) * μ ^ (k - j)‖ *
              (‖(TauCeti.realPart E ((S ^ j) v)).1‖ +
                ‖(TauCeti.imaginaryPart E ((S ^ j) v)).1‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact norm_realPart_smul_le _ _
      _ = ∑ j ∈ Finset.range d,
            ((Nat.choose k j : ℝ) * ‖μ‖ ^ (k - j)) *
              (‖(TauCeti.realPart E ((S ^ j) v)).1‖ +
                ‖(TauCeti.imaginaryPart E ((S ^ j) v)).1‖) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hsum_zero : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range d,
      ((Nat.choose k j : ℝ) * ‖μ‖ ^ (k - j)) *
        (‖(TauCeti.realPart E ((S ^ j) v)).1‖ +
          ‖(TauCeti.imaginaryPart E ((S ^ j) v)).1‖)) atTop (𝓝 0) := by
    refine tendsto_finset_sum_nhds_zero (Finset.range d) _ fun j _ ↦ ?_
    simpa only [zero_mul] using
      (tendsto_choose_mul_pow_sub_nhds_zero j (norm_nonneg μ) hμ).mul_const
        (‖(TauCeti.realPart E ((S ^ j) v)).1‖ + ‖(TauCeti.imaginaryPart E ((S ^ j) v)).1‖)
  exact squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hbound hsum_zero

private lemma abs_tangInner_tangentHessOp_le {p' n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : SphereConfig (p' + 1) n)
    (U : {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig V U}) :
    |tangInner U (tangentHessOp M V U)| ≤
      ((∑ j : Fin n, ∑ l : Fin n, |M j l|) +
        ∑ j : Fin n, |⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ|) *
        ‖U.1‖ ^ 2 := by
  rw [tangInner_tangentHessOp_self, hessianQuad_def]
  have hnormj : ∀ j : Fin n, ‖U.1 j‖ ≤ ‖U.1‖ := fun j ↦ norm_le_pi_norm U.1 j
  have h1 : |∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U.1 j, U.1 l⟫_ℝ| ≤
      (∑ j : Fin n, ∑ l : Fin n, |M j l|) * ‖U.1‖ ^ 2 := by
    calc |∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U.1 j, U.1 l⟫_ℝ|
        ≤ ∑ j : Fin n, |∑ l : Fin n, M j l * ⟪U.1 j, U.1 l⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ∑ l : Fin n, |M j l * ⟪U.1 j, U.1 l⟫_ℝ| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ∑ l : Fin n, |M j l| * ‖U.1‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |⟪U.1 j, U.1 l⟫_ℝ| ≤ ‖U.1 j‖ * ‖U.1 l‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖U.1‖ * ‖U.1‖ := mul_le_mul (hnormj j) (hnormj l) (norm_nonneg _) (norm_nonneg _)
            _ = ‖U.1‖ ^ 2 := (sq _).symm
      _ = (∑ j : Fin n, ∑ l : Fin n, |M j l|) * ‖U.1‖ ^ 2 := by
          simp_rw [← Finset.sum_mul]
  have h2 : |∑ j : Fin n,
      ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ * ‖U.1 j‖ ^ 2| ≤
      (∑ j : Fin n, |⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ|) *
        ‖U.1‖ ^ 2 := by
    calc |∑ j : Fin n,
          ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ * ‖U.1 j‖ ^ 2|
        ≤ ∑ j : Fin n,
            |⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ *
              ‖U.1 j‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n,
            |⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ| *
              ‖U.1‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖U.1 j‖)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hnormj j) 2) (abs_nonneg _)
      _ = (∑ j : Fin n,
            |⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ|) *
            ‖U.1‖ ^ 2 := (Finset.sum_mul _ _ _).symm
  calc |∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U.1 j, U.1 l⟫_ℝ -
        ∑ j : Fin n,
          ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ * ‖U.1 j‖ ^ 2|
      ≤ |∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U.1 j, U.1 l⟫_ℝ| +
        |∑ j : Fin n,
          ⟪(V j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs V) j⟫_ℝ * ‖U.1 j‖ ^ 2| :=
        abs_sub _ _
    _ ≤ _ := by linarith

/-- **Strict saddle instability (`Lemma 4.2`, `bare_jrnl.tex:1154-1156`)**:
every strict saddle point `V*` of `bmObjective M` (with symmetric zero-diagonal `M` and valid
step sizes `θ`) is an unstable critical point of `hSM`. -/
theorem un_stable_fix {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hsaddle : IsStrictSaddle M Vstar) :
    Vstar ∈ unstableCriticalPoints M θ hθ := by
  rw [isStrictSaddle_def] at hsaddle
  rcases hsaddle with ⟨hcrit, U₀_vec, hU₀_tang, hU₀_neg⟩
  let E := {U : Fin n → EuclideanSpace ℝ (Fin (p' + 1)) // IsTangentConfig Vstar U}
  let hfix : hSM M θ hθ Vstar = Vstar := hSM_fix_of_isCriticalPoint hθ hcrit
  let T : E →ₗ[ℝ] E := dhSMTangentOp M θ hθ Vstar hfix
  let U₀ : E := ⟨U₀_vec, hU₀_tang⟩
  have hU₀_H : tangInner U₀ (tangentHessOp M Vstar U₀) < 0 := by
    rwa [tangInner_tangentHessOp_self]
  by_contra hnot
  have hle_one : ∀ μ : ℂ, Module.End.HasEigenvalue (T.baseChange ℂ) μ → ‖μ‖ ≤ 1 := by
    intro μ hμ
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hfix, μ, (hasEigenvalue_baseChange_dhSM_iff M θ hθ Vstar hfix μ).mpr hμ, hgt⟩
  have hfinC : FiniteDimensional ℂ (ℂ ⊗[ℝ] E) := finiteDimensional_complex_tangentConfig Vstar
  have htop := Module.End.iSup_maxGenEigenspace_eq_top (T.baseChange ℂ)
  have hmem : (1 ⊗ₜ[ℝ] U₀ : ℂ ⊗[ℝ] E) ∈
      ⨆ μ : ℂ, Module.End.maxGenEigenspace (T.baseChange ℂ) μ := by
    rw [htop]
    trivial
  obtain ⟨m, hm_mem, hm_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  let z₁ : E := TauCeti.realPart E (m 1)
  have hm1_eig : (T.baseChange ℂ) (m 1) = m 1 := by
    have hm1 := hm_mem 1
    rw [dhSMTangentOp_maxGenEigenspace_one hM_symm hM_diag hθ hcrit,
      Module.End.mem_eigenspace_iff, one_smul] at hm1
    exact hm1
  have hz₁_fix : T z₁ = z₁ := by
    dsimp only [z₁]
    rw [← TauCeti.realPart_baseChange T (m 1), hm1_eig]
  have hz₁_pow : ∀ k : ℕ, (T ^ k) z₁ = z₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Module.End.iterate_succ', LinearMap.comp_apply, ih, hz₁_fix]
  have hz₁_H : tangentHessOp M Vstar z₁ = 0 :=
    dhSMTangentOp_fixed_hessian_zero hM_diag hθ hcrit hz₁_fix
  let r : ℕ → E := fun k ↦ (T ^ k) U₀ - z₁
  have hr_eq : ∀ k : ℕ,
      r k = ∑ μ ∈ m.support.erase 1, TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ)) := by
    intro k
    have hsum_m : (∑ μ ∈ m.support, m μ) = 1 ⊗ₜ[ℝ] U₀ := hm_sum
    have hpow_m : 1 ⊗ₜ[ℝ] ((T ^ k) U₀) =
        ∑ μ ∈ m.support, ((T.baseChange ℂ) ^ k) (m μ) := by
      rw [← LinearMap.baseChange_tmul, LinearMap.baseChange_pow, ← hsum_m, map_sum]
    have hTpow : (T ^ k) U₀ =
        ∑ μ ∈ m.support, TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ)) := by
      calc (T ^ k) U₀ = TauCeti.realPart E (1 ⊗ₜ[ℝ] ((T ^ k) U₀)) :=
            (TauCeti.realPart_one_tmul E ((T ^ k) U₀)).symm
        _ = TauCeti.realPart E (∑ μ ∈ m.support, ((T.baseChange ℂ) ^ k) (m μ)) := by rw [hpow_m]
        _ = ∑ μ ∈ m.support, TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ)) := map_sum _ _ _
    have h1_term : TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m 1)) = z₁ := by
      rw [← LinearMap.baseChange_pow, TauCeti.realPart_baseChange, hz₁_pow k]
    dsimp only [r]
    rw [hTpow]
    by_cases h1 : (1 : ℂ) ∈ m.support
    · rw [← Finset.add_sum_erase m.support _ h1, h1_term, add_sub_cancel_left]
    · have hm1_zero : m 1 = 0 := Finsupp.notMem_support_iff.mp h1
      have hz1_zero : z₁ = 0 := by simp [z₁, hm1_zero]
      rw [hz1_zero, sub_zero, Finset.erase_eq_of_notMem h1]
  have hr_tendsto : Tendsto (fun k : ℕ ↦ ‖(r k).1‖) atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, ‖(r k).1‖ ≤
        ∑ μ ∈ m.support.erase 1, ‖(TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ))).1‖ := by
      intro k
      rw [hr_eq k]
      have hcoe : (∑ μ ∈ m.support.erase 1,
          TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ))).1 =
          ∑ μ ∈ m.support.erase 1,
            (TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ))).1 := by
        induction m.support.erase 1 using Finset.induction_on with
        | empty => simp [tangentConfig_zero_val]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, tangentConfig_add_val, ih]
      rw [hcoe]
      exact norm_sum_le _ _
    have hsum_zero : Tendsto (fun k : ℕ ↦
        ∑ μ ∈ m.support.erase 1, ‖(TauCeti.realPart E (((T.baseChange ℂ) ^ k) (m μ))).1‖)
        atTop (𝓝 0) := by
      refine tendsto_finset_sum_nhds_zero (m.support.erase 1) _ fun μ hμ ↦ ?_
      obtain ⟨hμ_ne, hμ_supp⟩ := Finset.mem_erase.mp hμ
      have hmμ_ne : m μ ≠ 0 := Finsupp.mem_support_iff.mp hμ_supp
      have hmμ_mem := hm_mem μ
      have hne_bot : Module.End.maxGenEigenspace (T.baseChange ℂ) μ ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        exact ⟨m μ, hmμ_mem, hmμ_ne⟩
      have hμ_eig : Module.End.HasEigenvalue (T.baseChange ℂ) μ := by
        have hnt : Nontrivial (ℂ ⊗[ℝ] E) := ⟨⟨m μ, 0, hmμ_ne⟩⟩
        rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne_bot
        exact Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ (ℂ ⊗[ℝ] E))
          hne_bot
      have hμ_le : ‖μ‖ ≤ 1 := hle_one μ hμ_eig
      have hμ_ne_one : ‖μ‖ ≠ 1 := fun heq ↦
        hμ_ne (dhSMTangentOp_no_unit_circle_eigenvalue_ne_one hM_symm hM_diag hθ hcrit hμ_eig heq)
      have hμ_lt : ‖μ‖ < 1 := lt_of_le_of_ne hμ_le hμ_ne_one
      exact tendsto_realPart_pow_of_norm_lt_one T hμ_lt hmμ_mem
    exact squeeze_zero (fun k ↦ norm_nonneg _) hbound hsum_zero
  let C : ℝ := (∑ j : Fin n, ∑ l : Fin n, |M j l|) +
    ∑ j : Fin n, |⟪(Vstar j : EuclideanSpace ℝ (Fin (p' + 1))), gradVec M (configVecs Vstar) j⟫_ℝ|
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have hH_rk : ∀ k : ℕ,
      tangInner ((T ^ k) U₀) (tangentHessOp M Vstar ((T ^ k) U₀)) =
        tangInner (r k) (tangentHessOp M Vstar (r k)) := fun k ↦ by
    have hsplit : (T ^ k) U₀ = z₁ + r k := by dsimp only [r]; abel
    rw [hsplit, map_add, tangInner_add_left, tangInner_add_right, tangInner_add_right,
      tangentHessOp_symm hM_symm Vstar z₁ (r k), hz₁_H]
    simp only [tangInner_zero_left, tangInner_zero_right, zero_add]
  have hquad_tendsto :
      Tendsto (fun k : ℕ ↦ C * ‖(r k).1‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using ((hr_tendsto.pow 2).const_mul C)
  have hsmall : ∀ᶠ k in atTop, C * ‖(r k).1‖ ^ 2 < -tangInner U₀ (tangentHessOp M Vstar U₀) :=
    hquad_tendsto.eventually (gt_mem_nhds (neg_pos.mpr hU₀_H))
  obtain ⟨k, hk⟩ := hsmall.exists
  have hmono := dhSMTangentOp_iterate_le hM_symm hM_diag hθ hcrit U₀ k
  have habs := abs_tangInner_tangentHessOp_le M Vstar (r k)
  change |tangInner (r k) (tangentHessOp M Vstar (r k))| ≤ C * ‖(r k).1‖ ^ 2 at habs
  have hneg_le : -(C * ‖(r k).1‖ ^ 2) ≤ tangInner (r k) (tangentHessOp M Vstar (r k)) :=
    (abs_le.mp habs).1
  rw [← hH_rk k] at hneg_le
  linarith

/-- Inclusion form $\mathcal{X}^* \subseteq \mathcal{A}_g^*$ of `Lemma 4.2`. -/
theorem un_stable_fix_subset {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1) :
    {Vstar : SphereConfig (p' + 1) n | IsStrictSaddle M Vstar} ⊆
      unstableCriticalPoints M θ hθ :=
  fun _ hsaddle ↦ un_stable_fix hM_symm hM_diag hθ hsaddle

/-- Dimension-$p$ form of `Lemma 4.2` matching `If p > \sqrt{2n}` verbatim:
under `Real.sqrt (2 * n) < p`, `1 ≤ p` holds and every strict saddle point satisfies
`IsUnstableCriticalPoint M θ hθ Vstar`. -/
theorem un_stable_fix_of_sqrt_lt {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0)
    (hp_sqrt : Real.sqrt (2 * (n : ℝ)) < (p : ℝ)) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig p n} (hsaddle : IsStrictSaddle M Vstar) :
    IsUnstableCriticalPoint M θ hθ Vstar := by
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    have hnn : 0 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
    rw [hpz, Nat.cast_zero] at hp_sqrt
    linarith
  obtain ⟨p', hp⟩ : ∃ p' : ℕ, p = p' + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
  subst hp
  rw [isUnstableCriticalPoint_succ_iff]
  exact un_stable_fix hM_symm hM_diag hθ hsaddle

/-- Explicit `(p' + 1) > \sqrt{2n}` variant of `Lemma 4.2` combining the rank
inequality `2 * n < (p' + 1) ^ 2` with `V* ∈ unstableCriticalPoints M θ hθ`. -/
theorem un_stable_fix_succ_sqrt_lt {p' n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_symm : M.IsSymm) (hM_diag : ∀ j : Fin n, M j j = 0)
    (hp_sqrt : Real.sqrt (2 * (n : ℝ)) < (p' + 1 : ℝ)) {θ : Fin n → ℝ}
    (hθ : ∀ j : Fin n, 0 < θ j ∧ θ j * (∑ l : Fin n with l ≠ j, |M j l|) < 1)
    {Vstar : SphereConfig (p' + 1) n} (hsaddle : IsStrictSaddle M Vstar) :
    2 * n < (p' + 1) ^ 2 ∧ Vstar ∈ unstableCriticalPoints M θ hθ := by
  have hsq : (2 * (n : ℝ)) < ((p' + 1 : ℕ) : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    calc 2 * (n : ℝ) = (Real.sqrt (2 * (n : ℝ))) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < ((p' + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
  have h2n : 2 * n < (p' + 1) ^ 2 := by exact_mod_cast hsq
  exact ⟨h2n, un_stable_fix hM_symm hM_diag hθ hsaddle⟩

/-- Distributed formulation of `Lemma 4.2` under `AgentDecomposition`,
`AssumptionPro`, and `ValidSyncStepSize`. -/
theorem un_stable_fix_distributed {m n p : ℕ} {d : AgentDecomposition m n} {θ : Fin n → ℝ}
    (hpro : AssumptionPro d p) (hθ : ValidSyncStepSize d θ)
    {Vstar : SphereConfig p n} (hsaddle : IsStrictSaddle d.globalMatrix Vstar) :
    IsUnstableCriticalPoint d.globalMatrix θ (validSyncStepSize_globalRow_lt_one' hθ) Vstar :=
  un_stable_fix_of_sqrt_lt d.globalMatrix_isSymm hpro.M_diag_zero hpro.p_gt_sqrt
    (validSyncStepSize_globalRow_lt_one' hθ) hsaddle

end StrictSaddleInstability

end Papers.arxiv_2104_00360
