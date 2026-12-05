module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.LieAlgebroid.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Anchored Smooth Vector Bundles, `E`-Forms, `E`-Bilinear Forms, and `E`-Connections

This module establishes the foundational smooth vector-bundle carriers for
`arXiv:2108.10199` (*'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections*,
Section 3, Eqs. `ec1`–`ec3`, `ec10`):

1. **`E`-`p`-forms `Ω^p(E)`**: `EForm I F V p` as `C^∞(M, ℝ)`-multilinear alternating maps on
   `Γ(E)`, degree-`0`/`1` identifications `eFormZeroEquiv`/`eFormOneEquiv`, interior contraction
   `eInterior` (`ι_v`), and exterior product `eWedge` (`∧`) via `AlternatingMap.wedge`.
2. **Anchored vector bundles `(E, ρ)`**: `AnchoredBundle I F V`, the `C^∞(M, ℝ)`-linear anchor
   map `anchorField : Γ(E) → 𝔛(M)`, directional derivative `anchorDeriv`, coboundary
   `anchorCoboundary : C^∞(M, ℝ) → Ω¹(E)`, and bridge `AnchoredBundle.ofLieAlgebroid`.
3. **Bilinear tensors and linear `E`-connections**: `EBilinearForm I F V`, `EConn A F_W W`,
   `LinearEConn A`, non-metricity `eNonMetricity` (`Q(∇, g)`), `IsEMetricCompatible`,
   the difference tensor `connDiff` (`Δ(∇, ∇')`), and `eSecondCovDeriv` (`∇²`).

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, Eqs. `ec1`–`ec3`,
  `ec10`, `dc2`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle Manifold VectorField TauCeti
open scoped ContDiff

namespace Papers.arxiv_2108_10199

section EForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### `E`-`p`-forms, interior contraction, and exterior product -/

variable (I F V) in
/-- Smooth `E`-`p`-forms `Ω^p(E)` on a smooth real vector bundle `V → M`, modeled as
alternating `C^∞(M, ℝ)`-multilinear maps on `Γ(E)` valued in `C^∞(M, ℝ)`. -/
abbrev EForm (p : ℕ) : Type _ :=
  Cₛ^∞⟮I; F, V⟯ [⋀^Fin p]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯

variable (I F V) in
/-- Smooth `E`-`1`-forms `Ω¹(E) = Hom_{C^∞(M, ℝ)}(Γ(E), C^∞(M, ℝ))`. -/
abbrev EOneForm : Type _ :=
  Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯

/-- Canonical `C^∞(M, ℝ)`-linear identification of `EForm I F V 0` with `C^∞⟮I, M; ℝ⟯`. -/
def eFormZeroEquiv : EForm I F V 0 ≃ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
  AlternatingMap.constLinearEquivOfIsEmpty.symm

@[simp, grind =]
theorem eFormZeroEquiv_apply (Ω : EForm I F V 0) : eFormZeroEquiv Ω = Ω 0 := by
  rw [eFormZeroEquiv]; rfl

@[simp, grind =]
theorem eFormZeroEquiv_symm_apply (f : C^∞⟮I, M; ℝ⟯) (v : Fin 0 → Cₛ^∞⟮I; F, V⟯) :
    (eFormZeroEquiv.symm f : EForm I F V 0) v = f := by
  rw [eFormZeroEquiv]; rfl

/-- Canonical `C^∞(M, ℝ)`-linear equivalence between `EForm I F V 1` and `EOneForm I F V`. -/
def eFormOneEquiv : EForm I F V 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] EOneForm I F V where
  toFun Ω :=
    { toFun u := Ω ![u]
      map_add' u₁ u₂ := by
        have h : ![u₁ + u₂] = Function.update ![u₁] 0 (u₁ + u₂) := by
          ext i; fin_cases i; rfl
        have h₁ : Function.update ![u₁] (0 : Fin 1) u₁ = ![u₁] := by
          ext i; fin_cases i; rfl
        have h₂ : Function.update ![u₁] (0 : Fin 1) u₂ = ![u₂] := by
          ext i; fin_cases i; rfl
        rw [h, AlternatingMap.map_update_add, h₁, h₂]
      map_smul' f u := by
        have h : ![f • u] = Function.update ![u] 0 (f • u) := by
          ext i; fin_cases i; rfl
        have h₁ : Function.update ![u] (0 : Fin 1) u = ![u] := by
          ext i; fin_cases i; rfl
        rw [h, AlternatingMap.map_update_smul, h₁, RingHom.id_apply] }
  invFun α := AlternatingMap.ofSubsingleton C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ C^∞⟮I, M; ℝ⟯ (0 : Fin 1) α
  left_inv Ω := by
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    conv_rhs => rw [hv]
    rfl
  right_inv α := by ext u x; rfl
  map_add' _ _ := by ext u x; rfl
  map_smul' _ _ := by ext u x; rfl

@[simp, grind =]
theorem eFormOneEquiv_apply (Ω : EForm I F V 1) (u : Cₛ^∞⟮I; F, V⟯) :
    eFormOneEquiv Ω u = Ω ![u] := by rfl

@[simp, grind =]
theorem eFormOneEquiv_symm_apply (α : EOneForm I F V) (v : Fin 1 → Cₛ^∞⟮I; F, V⟯) :
    eFormOneEquiv.symm α v = α (v 0) := by rfl

/-- `E`-interior product `ι_v : Ω^{p + 1}(E) →ₗ[C^∞(M, ℝ)] Ω^p(E)` inserting `v : Γ(E)` into the
first argument slot. -/
def eInterior {p : ℕ} :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] EForm I F V (p + 1) →ₗ[C^∞⟮I, M; ℝ⟯] EForm I F V p :=
  AlternatingMap.curryLeftLinearMap.flip

/-- Evaluation formula `(eInterior v Ω) w = Ω (Matrix.vecCons v w)`. -/
@[simp, grind =]
theorem eInterior_apply {p : ℕ} (v : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V (p + 1))
    (w : Fin p → Cₛ^∞⟮I; F, V⟯) : eInterior v Ω w = Ω (Matrix.vecCons v w) := by rfl

/-- Repeated `E`-interior product with the same section vanishes: `ι_v (ι_v Ω) = 0`. -/
@[simp, grind =]
theorem eInterior_self {p : ℕ} (v : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V (p + 2)) :
    eInterior v (eInterior v Ω) = 0 := by
  exact Ω.curryLeft_same v

/-- Anticommutativity of `E`-interior products: `ι_u (ι_v Ω) = - ι_v (ι_u Ω)`. -/
theorem eInterior_swap {p : ℕ} (u v : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V (p + 2)) :
    eInterior u (eInterior v Ω) = -eInterior v (eInterior u Ω) := by
  exact Ω.curryLeft_curryLeft_eq_neg v u

/-- Degree-zero pairing `⟨α, v⟩ = α(v)` matching `⟨·, ·⟩` on `E`-1-forms. -/
theorem eInterior_one (v : Cₛ^∞⟮I; F, V⟯) (α : EOneForm I F V) :
    eFormZeroEquiv (eInterior v (eFormOneEquiv.symm α)) = α v := by
  rw [eFormZeroEquiv_apply, eInterior_apply, eFormOneEquiv_symm_apply]; rfl

/-- Exterior product `Ω₁ ∧ Ω₂` of `E`-forms via `AlternatingMap.wedge`. -/
def eWedge {k l : ℕ} :
    EForm I F V k →ₗ[C^∞⟮I, M; ℝ⟯] EForm I F V l →ₗ[C^∞⟮I, M; ℝ⟯] EForm I F V (k + l) :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun Ω₁ Ω₂ ↦ AlternatingMap.wedge Ω₁ Ω₂)
    (fun _ _ _ ↦ AlternatingMap.wedge_add_left _ _ _)
    (fun _ _ _ ↦ AlternatingMap.wedge_smul_algebra_left _ _ _)
    (fun _ _ _ ↦ AlternatingMap.wedge_add_right _ _ _)
    (fun _ _ _ ↦ AlternatingMap.wedge_smul_algebra_right _ _ _)

/-- Evaluation of `eWedge` on `E`-forms agrees with `AlternatingMap.wedge`. -/
theorem eWedge_def {k l : ℕ} (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l) :
    eWedge Ω₁ Ω₂ = AlternatingMap.wedge Ω₁ Ω₂ := by rfl

@[simp, grind =]
theorem eWedge_apply_one_one (α β : EForm I F V 1) (u v : Cₛ^∞⟮I; F, V⟯) :
    eWedge α β ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  rw [eWedge_def, AlternatingMap.wedge_one_one_apply]

@[simp]
theorem eWedge_apply_zero_left {l : ℕ} (f : EForm I F V 0) (Ω : EForm I F V l)
    (v : Fin (0 + l) → Cₛ^∞⟮I; F, V⟯) :
    eWedge f Ω v = f 0 * Ω (v ∘ Fin.natAdd 0) := by
  rw [eWedge_def, AlternatingMap.wedge_zero_deg_left_apply]

@[simp]
theorem eWedge_apply_zero_right {k : ℕ} (Ω : EForm I F V k) (f : EForm I F V 0)
    (v : Fin k → Cₛ^∞⟮I; F, V⟯) :
    eWedge Ω f v = Ω v * f 0 := by
  rw [eWedge_def, AlternatingMap.wedge_zero_deg_right_apply]

/-- Graded commutativity of `eWedge`: `Ω₂ ∧ Ω₁` equals `(-1)^{k l} Ω₁ ∧ Ω₂` up to degree cast. -/
theorem eWedge_comm {k l : ℕ} (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l) :
    (eWedge Ω₂ Ω₁).domDomCongr (finCongr (Nat.add_comm l k)) =
      (-1 : ℤ) ^ (k * l) • eWedge Ω₁ Ω₂ := by
  rw [eWedge_def, eWedge_def]
  exact AlternatingMap.wedge_comm Ω₁ Ω₂

/-- Associativity of `eWedge` up to degree cast. -/
theorem eWedge_assoc {k l m : ℕ} (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l)
    (Ω₃ : EForm I F V m) :
    (eWedge (eWedge Ω₁ Ω₂) Ω₃).domDomCongr (finCongr (Nat.add_assoc k l m)) =
      eWedge Ω₁ (eWedge Ω₂ Ω₃) := by
  simp only [eWedge_def]
  exact AlternatingMap.wedge_assoc Ω₁ Ω₂ Ω₃

/-- `eInterior` is a degree-`(-1)` graded derivation with respect to `eWedge`. -/
theorem eInterior_eWedge {k l : ℕ} (u : Cₛ^∞⟮I; F, V⟯) (Ω₁ : EForm I F V (k + 1))
    (Ω₂ : EForm I F V (l + 1)) :
    eInterior u (eWedge (k := k + 1) (l := l + 1) Ω₁ Ω₂) =
      (eWedge (k := k) (l := l + 1) (eInterior u Ω₁) Ω₂).domDomCongr
          (finCongr (show k + (l + 1) = k + 1 + l by omega)) +
        (-1 : ℤ) ^ (k + 1) • eWedge (k := k + 1) (l := l) Ω₁ (eInterior u Ω₂) := by
  simp only [eWedge_def]
  exact AlternatingMap.curryLeft_wedge Ω₁ Ω₂ u

/-- `eInterior` of a wedge of two `E`-`1`-forms:
`ι_u (α ∧ β) = α(u) • β - β(u) • α`. -/
theorem eInterior_eWedge_one_one (u : Cₛ^∞⟮I; F, V⟯) (α β : EForm I F V 1) :
    eInterior u (eWedge (k := 1) (l := 1) α β) =
      (α ![u] • β - β ![u] • α).domDomCongr (finCongr (show 1 = 1 + 0 by omega)) := by
  ext v x
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  have hcons : Matrix.vecCons u ![v 0] = ![u, v 0] := by ext i; fin_cases i <;> rfl
  have hcast : (![v 0] ∘ ⇑(finCongr (show 1 = 1 + 0 by omega))) = ![v 0] := by
    ext i; fin_cases i; rfl
  rw [hv, eInterior_apply, hcons, eWedge_apply_one_one]
  simp only [AlternatingMap.domDomCongr_apply, _root_.sub_apply, _root_.smul_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, hcast]
  ring

/-- `eInterior` of a wedge of a `0`-form with a `(l + 1)`-form. -/
theorem eInterior_eWedge_zero_succ {l : ℕ} (u : Cₛ^∞⟮I; F, V⟯) (f : EForm I F V 0)
    (Ω : EForm I F V (l + 1)) :
    eInterior u (eWedge (k := 0) (l := l + 1) f Ω) =
      eWedge (k := 0) (l := l) f (eInterior u Ω) := by
  ext v x
  rw [eInterior_apply, eWedge_apply_zero_left, eWedge_apply_zero_left, eInterior_apply]
  have hvec : Matrix.vecCons u v ∘ Fin.natAdd 0 = Matrix.vecCons u (v ∘ Fin.natAdd 0) := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hvec]

/-- `eInterior` of a wedge of a `(k + 1)`-form with a `0`-form. -/
theorem eInterior_eWedge_succ_zero {k : ℕ} (u : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V (k + 1))
    (f : EForm I F V 0) :
    eInterior u (eWedge (k := k + 1) (l := 0) Ω f) =
      eWedge (k := k) (l := 0) (eInterior u Ω) f := by
  ext v x
  rw [eInterior_apply, eWedge_apply_zero_right, eWedge_apply_zero_right, eInterior_apply]

/-! ### `E`-bilinear forms (`ec1`) -/

variable (I F V) in
/-- A symmetric `C^∞(M, ℝ)`-bilinear `(0, 2)`-type `E`-tensor on `V`. -/
@[ext]
structure EBilinearForm where
  /-- Underlying `C^∞(M, ℝ)`-bilinear map `Γ(E) × Γ(E) → C^∞(M, ℝ)`. -/
  toFun : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯
  /-- Symmetry `g(u, v) = g(v, u)`. -/
  symm' (u v : Cₛ^∞⟮I; F, V⟯) : toFun u v = toFun v u

/-- Coerce an `EBilinearForm` to a curried bilinear evaluation function on smooth sections. -/
instance : CoeFun (EBilinearForm I F V)
    (fun _ ↦ Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → C^∞⟮I, M; ℝ⟯) :=
  ⟨fun g u v ↦ g.toFun u v⟩

namespace EBilinearForm

variable (g : EBilinearForm I F V)

theorem apply_eq (u v : Cₛ^∞⟮I; F, V⟯) : g u v = g.toFun u v := by rfl

theorem symm (u v : Cₛ^∞⟮I; F, V⟯) : g u v = g v u := g.symm' u v

theorem map_zero_left (v : Cₛ^∞⟮I; F, V⟯) : g 0 v = 0 := by
  change g.toFun 0 v = 0; simp

@[simp]
theorem map_zero_right (u : Cₛ^∞⟮I; F, V⟯) : g u 0 = 0 := by
  change g.toFun u 0 = 0; simp

theorem map_add_left (u₁ u₂ v : Cₛ^∞⟮I; F, V⟯) : g (u₁ + u₂) v = g u₁ v + g u₂ v := by
  change g.toFun (u₁ + u₂) v = g.toFun u₁ v + g.toFun u₂ v; simp

@[simp]
theorem map_add_right (u v₁ v₂ : Cₛ^∞⟮I; F, V⟯) : g u (v₁ + v₂) = g u v₁ + g u v₂ := by
  change g.toFun u (v₁ + v₂) = g.toFun u v₁ + g.toFun u v₂; simp

theorem map_neg_left (u v : Cₛ^∞⟮I; F, V⟯) : g (-u) v = -g u v := by
  change g.toFun (-u) v = -g.toFun u v; simp

@[simp]
theorem map_neg_right (u v : Cₛ^∞⟮I; F, V⟯) : g u (-v) = -g u v := by
  change g.toFun u (-v) = -g.toFun u v; simp

theorem map_sub_left (u₁ u₂ v : Cₛ^∞⟮I; F, V⟯) : g (u₁ - u₂) v = g u₁ v - g u₂ v := by
  change g.toFun (u₁ - u₂) v = g.toFun u₁ v - g.toFun u₂ v; simp

@[simp]
theorem map_sub_right (u v₁ v₂ : Cₛ^∞⟮I; F, V⟯) : g u (v₁ - v₂) = g u v₁ - g u v₂ := by
  change g.toFun u (v₁ - v₂) = g.toFun u v₁ - g.toFun u v₂; simp

theorem map_smul_left (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    g (f • u) v = f * g u v := by
  change g.toFun (f • u) v = f * g.toFun u v; simp [smul_eq_mul]

theorem map_smul_right (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    g u (f • v) = f * g u v := by
  change g.toFun u (f • v) = f * g.toFun u v; simp [smul_eq_mul]

end EBilinearForm

end EForms

section Anchored

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### Anchored smooth vector bundles `(E, ρ)` -/

variable (I F V) in
/-- An anchored smooth real vector bundle `(V, ρ)` over `M`: a smooth fiberwise linear bundle map
`ρ : V → TM` over the identity of `M`. -/
@[ext]
structure AnchoredBundle where
  /-- The smooth anchor bundle morphism `ρ : V → TM`. -/
  anchor : Cₛ^∞⟮I; F →L[ℝ] E, fun x ↦ V x →L[ℝ] TangentSpace I x⟯

/-- Canonical anchored bundle underlying a `TauCeti.LieAlgebroid`. -/
def AnchoredBundle.ofLieAlgebroid (L : TauCeti.LieAlgebroid I F V) : AnchoredBundle I F V :=
  ⟨L.anchor⟩

namespace AnchoredBundle

variable (A : AnchoredBundle I F V)

/-- Anchor map on smooth sections `ρ : Γ(E) →ₗ[C^∞(M, ℝ)] 𝔛(M)`. -/
def anchorField :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun a :=
    { toFun x := A.anchor x (a x)
      contMDiff_toFun := A.anchor.contMDiff.clm_bundle_apply a.contMDiff }
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp, grind =]
theorem anchorField_apply (a : Cₛ^∞⟮I; F, V⟯) (x : M) :
    A.anchorField a x = A.anchor x (a x) := by
  rw [anchorField]; rfl

/-- Directional derivative `ρ(a)(f)` of a smooth function `f` along the anchor of `a`. -/
def anchorDeriv (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation (A.anchorField a) f

theorem anchorDeriv_def (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv a f = vectorFieldDerivation (A.anchorField a) f := by
  rw [anchorDeriv]

@[simp, grind =]
theorem anchorDeriv_apply (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    A.anchorDeriv a f x = mvfderiv I f x (A.anchor x (a x)) := by
  rw [anchorDeriv, ContMDiffSection.vectorFieldDerivation_apply_apply, anchorField_apply]

@[simp]
theorem anchorDeriv_zero_left (f : C^∞⟮I, M; ℝ⟯) : A.anchorDeriv 0 f = 0 := by
  ext x; simp

@[simp]
theorem anchorDeriv_const_right (a : Cₛ^∞⟮I; F, V⟯) (c : ℝ) :
    A.anchorDeriv a (ContMDiffMap.const c) = 0 := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  rw [ContMDiffMap.const, ContMDiffMap.coeFn_mk, mvfderiv_const, _root_.zero_apply]

@[simp]
theorem anchorDeriv_zero_right (a : Cₛ^∞⟮I; F, V⟯) : A.anchorDeriv a 0 = 0 :=
  A.anchorDeriv_const_right a 0

@[simp]
theorem anchorDeriv_one_right (a : Cₛ^∞⟮I; F, V⟯) : A.anchorDeriv a 1 = 0 :=
  A.anchorDeriv_const_right a 1

@[simp]
theorem anchorDeriv_add_left (a b : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (a + b) f = A.anchorDeriv a f + A.anchorDeriv b f := by
  ext x; simp

@[simp]
theorem anchorDeriv_sub_left (a b : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (a - b) f = A.anchorDeriv a f - A.anchorDeriv b f := by
  ext x; simp

@[simp]
theorem anchorDeriv_neg_left (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (-a) f = -A.anchorDeriv a f := by
  ext x; simp

@[simp]
theorem anchorDeriv_smul_left (g : C^∞⟮I, M; ℝ⟯) (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (g • a) f = g * A.anchorDeriv a f := by
  ext x; simp

@[simp]
theorem anchorDeriv_const_smul_left (c : ℝ) (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (c • a) f = c • A.anchorDeriv a f := by
  ext x; simp

@[simp]
theorem anchorDeriv_add_right (a : Cₛ^∞⟮I; F, V⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv a (f + g) = A.anchorDeriv a f + A.anchorDeriv a g := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffMap.coe_add, Pi.add_apply,
    mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)), _root_.add_apply]

@[simp]
theorem anchorDeriv_mul_right (a : Cₛ^∞⟮I; F, V⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv a (f * g) = f * A.anchorDeriv a g + A.anchorDeriv a f * g := by
  ext x
  simp only [anchorDeriv_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.mul_apply,
    Pi.add_apply, mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)), _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem anchorDeriv_const_smul_right (a : Cₛ^∞⟮I; F, V⟯) (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv a (c • f) = c • A.anchorDeriv a f := by
  have hcf : c • f = ContMDiffMap.const c * f := by
    ext x
    change c * f x = (ContMDiffMap.const c : M → ℝ) x * f x
    rfl
  rw [hcf, anchorDeriv_mul_right, anchorDeriv_const_right, zero_mul, add_zero]
  ext x
  change (ContMDiffMap.const c : M → ℝ) x * A.anchorDeriv a f x = c * A.anchorDeriv a f x
  rfl

@[simp]
theorem anchorDeriv_sub_right (a : Cₛ^∞⟮I; F, V⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv a (f - g) = A.anchorDeriv a f - A.anchorDeriv a g := by
  rw [sub_eq_add_neg, anchorDeriv_add_right, ← neg_one_smul ℝ g,
    anchorDeriv_const_smul_right, neg_one_smul, sub_eq_add_neg]

@[simp]
theorem anchorDeriv_neg_right (a : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv a (-f) = -A.anchorDeriv a f := by
  simpa using A.anchorDeriv_sub_right a 0 f

/-- The coboundary operator `D : C^∞(M, ℝ) →ₗ[ℝ] Ω¹(E)` defined by `(Df)(u) = ρ(u)(f)`
(`dc2`). -/
def anchorCoboundary : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] EOneForm I F V where
  toFun f :=
    { toFun u := A.anchorDeriv u f
      map_add' u₁ u₂ := A.anchorDeriv_add_left u₁ u₂ f
      map_smul' g u := by rw [RingHom.id_apply, A.anchorDeriv_smul_left, smul_eq_mul] }
  map_add' f₁ f₂ := by ext u x; simp
  map_smul' c f := by ext u x; simp

@[simp, grind =]
theorem anchorCoboundary_apply (f : C^∞⟮I, M; ℝ⟯) (u : Cₛ^∞⟮I; F, V⟯) :
    A.anchorCoboundary f u = A.anchorDeriv u f := by
  rw [anchorCoboundary]; rfl

@[simp]
theorem anchorCoboundary_one : A.anchorCoboundary 1 = 0 := by ext u x; simp

theorem anchorCoboundary_mul (f g : C^∞⟮I, M; ℝ⟯) :
    A.anchorCoboundary (f * g) = f • A.anchorCoboundary g + g • A.anchorCoboundary f := by
  ext u x; simp; ring

theorem anchorDeriv_ofLieAlgebroid (L : TauCeti.LieAlgebroid I F V) (a : Cₛ^∞⟮I; F, V⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    (AnchoredBundle.ofLieAlgebroid L).anchorDeriv a f = L.anchorDeriv a f := by
  ext x; rw [anchorDeriv_apply, AnchoredBundle.ofLieAlgebroid, LieAlgebroid.anchorDeriv_apply]

/-! ### `E`-connections (`ec2`, `ec3`, `ec10`) -/

/-- An `E`-connection on a smooth vector bundle `W → M` over an anchored bundle `(V, ρ)` (`ec2`):
an `ℝ`-bilinear map `∇ : Γ(E) × Γ(W) → Γ(W)` that is `C^∞(M, ℝ)`-linear in the first slot
and satisfies `∇_v(f • r) = ρ(v)(f) • r + f • ∇_v r`. -/
@[ext]
structure EConn (A : AnchoredBundle I F V) (F_W : Type*) [NormedAddCommGroup F_W]
    [NormedSpace ℝ F_W] (W : M → Type*) [TopologicalSpace (TotalSpace F_W W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle F_W W] [VectorBundle ℝ F_W W] where
  /-- The covariant derivative operator `v ↦ ∇_v`. -/
  nabla : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F_W, W⟯
  /-- The Leibniz rule along the anchor derivation: `∇_v(f • r) = ρ(v)(f) • r + f • ∇_v r`. -/
  nabla_smul (v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (r : Cₛ^∞⟮I; F_W, W⟯) :
    nabla v (f • r) = A.anchorDeriv v f • r + f • nabla v r

/-- A linear `E`-connection on `V` itself (`ec2`). -/
abbrev LinearEConn (A : AnchoredBundle I F V) : Type _ := EConn A F V

namespace EConn

variable {A} {F_W : Type*} [NormedAddCommGroup F_W] [NormedSpace ℝ F_W] {W : M → Type*}
  [TopologicalSpace (TotalSpace F_W W)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle F_W W] [VectorBundle ℝ F_W W]

/-- Apply an `E`-connection `∇` to `(v, r)`. -/
instance : CoeFun (EConn A F_W W)
    (fun _ ↦ Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F_W, W⟯ → Cₛ^∞⟮I; F_W, W⟯) :=
  ⟨fun conn v r ↦ conn.nabla v r⟩

theorem apply_eq (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn v r = conn.nabla v r := by rfl

theorem coe_mk_apply
    (n : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F_W, W⟯)
    (h : ∀ v f r, n v (f • r) = A.anchorDeriv v f • r + f • n v r) (v : Cₛ^∞⟮I; F, V⟯)
    (r : Cₛ^∞⟮I; F_W, W⟯) :
    ({ nabla := n, nabla_smul := h } : EConn A F_W W) v r = n v r := by rfl

theorem map_zero_left (conn : EConn A F_W W) (r : Cₛ^∞⟮I; F_W, W⟯) : conn 0 r = 0 := by
  change conn.nabla 0 r = 0; simp

@[simp]
theorem map_zero_right (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) : conn v 0 = 0 := by
  change conn.nabla v 0 = 0; simp

theorem map_add_left (conn : EConn A F_W W) (u v : Cₛ^∞⟮I; F, V⟯) (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn (u + v) r = conn u r + conn v r := by
  change conn.nabla (u + v) r = conn.nabla u r + conn.nabla v r; simp

@[simp]
theorem map_add_right (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) (r₁ r₂ : Cₛ^∞⟮I; F_W, W⟯) :
    conn v (r₁ + r₂) = conn v r₁ + conn v r₂ := by
  change conn.nabla v (r₁ + r₂) = conn.nabla v r₁ + conn.nabla v r₂; simp

theorem map_neg_left (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn (-v) r = -conn v r := by
  change conn.nabla (-v) r = -conn.nabla v r; simp

@[simp]
theorem map_neg_right (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn v (-r) = -conn v r := by
  change conn.nabla v (-r) = -conn.nabla v r; simp

theorem map_sub_left (conn : EConn A F_W W) (u v : Cₛ^∞⟮I; F, V⟯) (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn (u - v) r = conn u r - conn v r := by
  change conn.nabla (u - v) r = conn.nabla u r - conn.nabla v r; simp

@[simp]
theorem map_sub_right (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) (r₁ r₂ : Cₛ^∞⟮I; F_W, W⟯) :
    conn v (r₁ - r₂) = conn v r₁ - conn v r₂ := by
  change conn.nabla v (r₁ - r₂) = conn.nabla v r₁ - conn.nabla v r₂; simp

theorem map_smul_left (conn : EConn A F_W W) (f : C^∞⟮I, M; ℝ⟯) (v : Cₛ^∞⟮I; F, V⟯)
    (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn (f • v) r = f • conn v r := by
  change conn.nabla (f • v) r = f • conn.nabla v r
  rw [conn.nabla.map_smul]; rfl

theorem map_const_smul_right (conn : EConn A F_W W) (c : ℝ) (v : Cₛ^∞⟮I; F, V⟯)
    (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn v (c • r) = c • conn v r := by
  change conn.nabla v (c • r) = c • conn.nabla v r; simp

theorem leibniz (conn : EConn A F_W W) (v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯)
    (r : Cₛ^∞⟮I; F_W, W⟯) :
    conn v (f • r) = A.anchorDeriv v f • r + f • conn v r :=
  conn.nabla_smul v f r

end EConn

variable {A}

/-- Difference `(0, 1)`-`E`-tensor `Δ(∇, ∇')(u, v) := ∇_u v - ∇'_u v` (`ec10`), bundled as a
`C^∞(M, ℝ)`-bilinear map. -/
def connDiff (conn conn' : LinearEConn A) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ conn u v - conn' u v)
    (fun _ _ _ ↦ by simp only [EConn.map_add_left]; abel)
    (fun f u v ↦ by simp only [EConn.map_smul_left, smul_sub])
    (fun _ _ _ ↦ by simp only [EConn.map_add_right]; abel)
    (fun f u v ↦ by
      simp only [conn.leibniz, conn'.leibniz]
      rw [smul_sub]
      abel)

@[simp, grind =]
theorem connDiff_apply (conn conn' : LinearEConn A) (u v : Cₛ^∞⟮I; F, V⟯) :
    connDiff conn conn' u v = conn u v - conn' u v := by
  rw [connDiff]; rfl

@[simp]
theorem connDiff_self (conn : LinearEConn A) : connDiff conn conn = 0 := by
  ext u v x; simp

theorem connDiff_swap (conn conn' : LinearEConn A) (u v : Cₛ^∞⟮I; F, V⟯) :
    connDiff conn' conn u v = -connDiff conn conn' u v := by
  rw [connDiff_apply, connDiff_apply, neg_sub]

theorem connDiff_add (conn₁ conn₂ conn₃ : LinearEConn A) (u v : Cₛ^∞⟮I; F, V⟯) :
    connDiff conn₁ conn₂ u v + connDiff conn₂ conn₃ u v = connDiff conn₁ conn₃ u v := by
  simp [sub_add_sub_cancel]

/-- Add a `C^∞(M, ℝ)`-bilinear difference tensor `D` to a linear `E`-connection `conn`. -/
def addTensor (conn : LinearEConn A)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) :
    LinearEConn A where
  nabla :=
    { toFun u :=
        { toFun v := conn u v + D u v
          map_add' _ _ := by simp only [map_add]; abel
          map_smul' c v := by
            simp only [EConn.map_const_smul_right, RingHom.id_apply]
            have hc : (D u) (c • v) = c • (D u) v :=
              LinearMapClass.map_smul_of_tower (D u) c v
            rw [hc, smul_add] }
      map_add' _ _ := LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        abel
      map_smul' f u := LinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_add,
          RingHom.id_apply] }
  nabla_smul u f v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, conn.leibniz, map_smul, smul_add]
    abel

@[simp, grind =]
theorem addTensor_apply (conn : LinearEConn A)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    addTensor conn D u v = conn u v + D u v := by
  rw [addTensor]; rfl

/-- `E`-non-metricity tensor `Q(∇, g)(u, v, w) := ρ(u)(g(v, w)) - g(∇_u v, w) - g(v, ∇_u w)`
(`ec3`, symmetric in `(v, w)` and `C^∞(M, ℝ)`-trilinear). -/
def eNonMetricity (conn : LinearEConn A) (g : EBilinearForm I F V) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      C^∞⟮I, M; ℝ⟯ where
  toFun u := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun v w ↦ A.anchorDeriv u (g v w) - g (conn u v) w - g v (conn u w))
    (fun _ _ _ ↦ by
      simp only [EBilinearForm.map_add_left, anchorDeriv_add_right, EConn.map_add_right]
      ring)
    (fun _ _ _ ↦ by
      simp only [EBilinearForm.map_smul_left, anchorDeriv_mul_right, conn.leibniz,
        EBilinearForm.map_add_left, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [EBilinearForm.map_add_right, anchorDeriv_add_right, EConn.map_add_right]
      ring)
    (fun _ _ _ ↦ by
      simp only [EBilinearForm.map_smul_right, anchorDeriv_mul_right, conn.leibniz,
        EBilinearForm.map_add_right, smul_eq_mul]
      ring)
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, anchorDeriv_add_left, EConn.map_add_left,
      EBilinearForm.map_add_left, EBilinearForm.map_add_right]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, EConn.map_smul_left,
      EBilinearForm.map_smul_left, EBilinearForm.map_smul_right, anchorDeriv_smul_left,
      smul_eq_mul, RingHom.id_apply]
    ring

@[simp, grind =]
theorem eNonMetricity_apply (conn : LinearEConn A) (g : EBilinearForm I F V)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eNonMetricity conn g u v w =
      A.anchorDeriv u (g v w) - g (conn u v) w - g v (conn u w) := by
  rw [eNonMetricity]; rfl

theorem eNonMetricity_symm (conn : LinearEConn A) (g : EBilinearForm I F V)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    eNonMetricity conn g u v w = eNonMetricity conn g u w v := by
  simp only [eNonMetricity_apply, g.symm v w, g.symm (conn u v) w, g.symm v (conn u w)]
  ring

/-- A linear `E`-connection `∇` is `E`-metric-`g`-compatible when `Q(∇, g) = 0`. -/
def IsEMetricCompatible (conn : LinearEConn A) (g : EBilinearForm I F V) : Prop :=
  eNonMetricity conn g = 0

@[simp, grind =]
theorem isEMetricCompatible_iff (conn : LinearEConn A) (g : EBilinearForm I F V) :
    IsEMetricCompatible conn g ↔
      ∀ u v w : Cₛ^∞⟮I; F, V⟯, A.anchorDeriv u (g v w) = g (conn u v) w + g v (conn u w) := by
  refine ⟨fun h u v w ↦ ?_, fun h ↦ ?_⟩
  · have hu := congrArg (fun T ↦ T u v w) h
    simpa only [LinearMap.zero_apply, eNonMetricity_apply, sub_sub, sub_eq_zero] using hu
  · ext u v w x
    have hx := congrArg (· x) (h u v w)
    simpa [sub_sub, sub_eq_zero] using hx

/-- Second-order `E`-covariant derivative `∇²_{u, v} w := ∇_u (∇_v w) - ∇_{∇_u v} w` (`eb9`/`pc8`).
-/
def eSecondCovDeriv (conn : LinearEConn A) (u v w : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  conn u (conn v w) - conn (conn u v) w

@[simp, grind =]
theorem eSecondCovDeriv_apply (conn : LinearEConn A) (u v w : Cₛ^∞⟮I; F, V⟯) :
    eSecondCovDeriv conn u v w = conn u (conn v w) - conn (conn u v) w := by
  rw [eSecondCovDeriv]

end AnchoredBundle

end Anchored

end Papers.arxiv_2108_10199
