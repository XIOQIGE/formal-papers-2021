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

public import Papers.arxiv_2108_10199.ContractionAndMetrics
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Almost-Leibniz, Local Pre-Leibniz, and Anti-Commutable Algebroids

Formalizes Section 3 (`dc1`–`dc7`, `dc10`–`dc11`, `pc1`–`pc2`, `pc1b`, `cc1`–`cc2`,
`ec4`–`ec21`) of `arXiv:2108.10199`: algebroid hierarchy, germ locality, anti-commutability and
admissible connections (`pc1`, `cc1`, `ConnAdmissibleEquiv`), affine map `^A \mathfrak{T}`,
`modifiedBracket`, `eTorsionOp` (`pc1b`, `pc2`, `cc2`), and local-frame formulas (`ec16`–`ec19b`).

## Source correspondence
* `main.tex` (`arXiv:2108.10199`, Section 3, lines 213–452).
-/

public section
noncomputable section

open Bundle Manifold Module VectorField TauCeti
open scoped ContDiff Topology

namespace Papers.arxiv_2108_10199
open AnchoredBundle (EConn anchorDeriv_one_right anchorDeriv_smul_left anchorCoboundary_apply)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [IsManifold I ∞ M] in
private lemma section_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. Algebroid hierarchy (`dc1`–`dc2`, `dc5`–`dc7`, `dc10`–`dc11`) -/

/-- An almost-Leibniz algebroid `(E, ρ, [·, ·]_E)` over `M` (`dc1`, `ec4`). -/
@[ext] structure AlmostLeibnizAlgebroid (A : AnchoredBundle I F V) where
  /-- The `ℝ`-bilinear bracket `[·, ·]_E : Γ(E) × Γ(E) → Γ(E)`. -/
  bracket : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯
  /-- Right-Leibniz rule (`ec4`): `[u, f • v]_E = ρ(u)(f) • v + f • [u, v]_E`. -/
  bracket_smul_right (u v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    bracket u (f • v) = A.anchorDeriv u f • v + f • bracket u v

/-- View any `TauCeti.LieAlgebroid` as an `AlmostLeibnizAlgebroid`. -/
def AlmostLeibnizAlgebroid.ofLieAlgebroid (L : TauCeti.LieAlgebroid I F V) :
    AlmostLeibnizAlgebroid (AnchoredBundle.ofLieAlgebroid L) :=
  ⟨L.bracket, fun u v f ↦ by
    rw [AnchoredBundle.anchorDeriv_ofLieAlgebroid, L.bracket_smul_right, add_comm]⟩
@[simp] theorem AlmostLeibnizAlgebroid.ofLieAlgebroid_bracket (L : TauCeti.LieAlgebroid I F V)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    (AlmostLeibnizAlgebroid.ofLieAlgebroid L).bracket u v = L.bracket u v := by
  rw [AlmostLeibnizAlgebroid.ofLieAlgebroid]

variable (I F V) in
/-- A `C^∞(M, ℝ)`-trilinear locality operator `L : Ω¹(E) × Γ(E) × Γ(E) → Γ(E)` (`dc2`). -/
abbrev LocalityOp : Type _ :=
  EOneForm I F V →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
    Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯

/-- A local almost-Leibniz algebroid `(E, ρ, [·, ·]_E, L)` (`dc2`, `ec5`). -/
@[ext] structure LocalAlmostLeibnizAlgebroid (A : AnchoredBundle I F V) extends
    AlmostLeibnizAlgebroid A where
  /-- The `C^∞(M, ℝ)`-trilinear locality operator `L`. -/
  locality : LocalityOp I F V
  /-- Left-Leibniz rule (`ec5`): `[f • u, v]_E = -ρ(v)(f) • u + f • [u, v]_E + L(Df, u, v)`. -/
  bracket_smul_left (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    bracket (f • u) v =
      -A.anchorDeriv v f • u + f • bracket u v + locality (A.anchorCoboundary f) u v

/-- An almost-dull algebroid `(E, ρ, [·, ·]_E)` (`dc5`, `ec19`). -/
@[ext] structure AlmostDullAlgebroid (A : AnchoredBundle I F V) where
  /-- The `ℝ`-bilinear bracket `[·, ·]_E : Γ(E) × Γ(E) → Γ(E)`. -/
  bracket : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯
  /-- Combined Leibniz rule (`ec19`). -/
  bracket_smul_smul (f₁ f₂ : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    bracket (f₁ • u) (f₂ • v) = (f₁ * f₂) • bracket u v +
      (f₁ * A.anchorDeriv u f₂) • v - (f₂ * A.anchorDeriv v f₁) • u

namespace AlmostDullAlgebroid
variable {A : AnchoredBundle I F V} (D : AlmostDullAlgebroid A)
/-- Right-Leibniz rule on an `AlmostDullAlgebroid`. -/
theorem bracket_smul_right (u v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    D.bracket u (f • v) = A.anchorDeriv u f • v + f • D.bracket u v := by
  simpa [anchorDeriv_one_right, add_comm] using D.bracket_smul_smul 1 f u v
/-- Left-Leibniz rule on an `AlmostDullAlgebroid`. -/
theorem bracket_smul_left (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    D.bracket (f • u) v = -A.anchorDeriv v f • u + f • D.bracket u v := by
  simpa [anchorDeriv_one_right, sub_eq_add_neg, add_comm, ← neg_smul] using
    D.bracket_smul_smul f 1 u v
/-- View an `AlmostDullAlgebroid` as an `AlmostLeibnizAlgebroid`. -/
def toAlmostLeibnizAlgebroid : AlmostLeibnizAlgebroid A := ⟨D.bracket, D.bracket_smul_right⟩
@[simp] theorem toAlmostLeibnizAlgebroid_bracket :
    D.toAlmostLeibnizAlgebroid.bracket = D.bracket := by rw [toAlmostLeibnizAlgebroid]
/-- View an `AlmostDullAlgebroid` as a `LocalAlmostLeibnizAlgebroid` with `locality = 0`. -/
def toLocalAlmostLeibniz : LocalAlmostLeibnizAlgebroid A :=
  ⟨D.toAlmostLeibnizAlgebroid, 0, fun f u v ↦ by simp [D.bracket_smul_left f u v]⟩
@[simp] theorem toLocalAlmostLeibniz_bracket : D.toLocalAlmostLeibniz.bracket = D.bracket := by
  rw [toLocalAlmostLeibniz, toAlmostLeibnizAlgebroid_bracket]
@[simp] theorem toLocalAlmostLeibniz_locality :
    D.toLocalAlmostLeibniz.locality = 0 := by rw [toLocalAlmostLeibniz]
/-- Construct an `AlmostDullAlgebroid` when `B.locality` vanishes on anchor coboundaries. -/
def ofLocalAlmostLeibniz {A : AnchoredBundle I F V} (B : LocalAlmostLeibnizAlgebroid A)
    (hL : ∀ f u v, B.locality (A.anchorCoboundary f) u v = 0) : AlmostDullAlgebroid A :=
  ⟨B.bracket, fun f₁ f₂ u v ↦ by
    rw [B.bracket_smul_left, anchorDeriv_smul_left, B.bracket_smul_right, LinearMap.map_smul, hL,
      smul_zero, add_zero, smul_add, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]; abel⟩
/-- Construct an `AlmostDullAlgebroid` from a `LocalAlmostLeibnizAlgebroid` with `L = 0`. -/
def ofLocalAlmostLeibnizZero {A : AnchoredBundle I F V} (B : LocalAlmostLeibnizAlgebroid A)
    (hL : B.locality = 0) : AlmostDullAlgebroid A :=
  ofLocalAlmostLeibniz B fun f u v ↦ by simp [hL]
@[simp] theorem ofLocalAlmostLeibnizZero_bracket {A : AnchoredBundle I F V}
    (B : LocalAlmostLeibnizAlgebroid A) (hL : B.locality = 0) :
    (ofLocalAlmostLeibnizZero B hL).bracket = B.bracket := by rw [ofLocalAlmostLeibnizZero]; rfl
end AlmostDullAlgebroid

/-- `LocalAlmostLeibnizAlgebroid` satisfies `ec19` iff `locality` vanishes on `Df` (`dc5`). -/
theorem almostDull_iff_locality_zero {A : AnchoredBundle I F V}
    (B : LocalAlmostLeibnizAlgebroid A) :
    (∀ f₁ f₂ u v, B.bracket (f₁ • u) (f₂ • v) = (f₁ * f₂) • B.bracket u v +
        (f₁ * A.anchorDeriv u f₂) • v - (f₂ * A.anchorDeriv v f₁) • u) ↔
      ∀ f u v, B.locality (A.anchorCoboundary f) u v = 0 := by
  refine ⟨fun h f u v ↦ ?_, fun h f₁ f₂ u v ↦
    (AlmostDullAlgebroid.ofLocalAlmostLeibniz B h).bracket_smul_smul f₁ f₂ u v⟩
  have h1 := h f 1 u v
  rw [one_smul, mul_one, AnchoredBundle.anchorDeriv_one_right, mul_zero, zero_smul, add_zero,
    one_mul, B.bracket_smul_left] at h1
  exact add_left_cancel (a := -A.anchorDeriv v f • u + f • B.bracket u v)
    (by rw [h1, sub_eq_add_neg, neg_smul]; abel)

/-- An almost-Lie algebroid (`dc6`): an almost-Leibniz algebroid with anti-symmetric bracket. -/
@[ext] structure AlmostLieAlgebroid (A : AnchoredBundle I F V) extends
    AlmostLeibnizAlgebroid A where
  /-- Anti-symmetry `[u, v]_E = -[v, u]_E`. -/
  bracket_antisymm (u v : Cₛ^∞⟮I; F, V⟯) : bracket u v = -bracket v u

namespace AlmostLieAlgebroid
variable {A : AnchoredBundle I F V} (B : AlmostLieAlgebroid A)
@[simp] theorem bracket_self (u : Cₛ^∞⟮I; F, V⟯) : B.bracket u u = 0 :=
  (smul_eq_zero.mp (by rw [two_smul]; nth_rw 2 [B.bracket_antisymm u u]; exact add_neg_cancel _ :
    (2 : ℝ) • B.bracket u u = 0)).resolve_left two_ne_zero
/-- View an `AlmostLieAlgebroid` as an `AlmostDullAlgebroid`. -/
def toAlmostDullAlgebroid : AlmostDullAlgebroid A :=
  ⟨B.bracket, fun f₁ f₂ u v ↦ by
    rw [B.bracket_antisymm (f₁ • u), B.bracket_smul_right, AnchoredBundle.anchorDeriv_smul_left,
      B.bracket_antisymm (f₂ • v) u, smul_neg, neg_add, neg_neg, B.bracket_smul_right, smul_add,
      smul_smul, smul_smul, sub_eq_add_neg]; abel⟩
@[simp] theorem toAlmostDullAlgebroid_bracket :
    B.toAlmostDullAlgebroid.bracket = B.bracket := by rw [toAlmostDullAlgebroid]
/-- View an `AlmostLieAlgebroid` as a `LocalAlmostLeibnizAlgebroid` with `locality = 0`. -/
def toLocalAlmostLeibniz : LocalAlmostLeibnizAlgebroid A :=
  B.toAlmostDullAlgebroid.toLocalAlmostLeibniz
@[simp] theorem toLocalAlmostLeibniz_bracket :
    B.toLocalAlmostLeibniz.bracket = B.bracket := by rw [toLocalAlmostLeibniz]; simp
@[simp] theorem toLocalAlmostLeibniz_locality :
    B.toLocalAlmostLeibniz.locality = 0 := by rw [toLocalAlmostLeibniz]; simp
/-- View any `TauCeti.LieAlgebroid` as an `AlmostLieAlgebroid`. -/
def ofLieAlgebroid (L : TauCeti.LieAlgebroid I F V) :
    AlmostLieAlgebroid (AnchoredBundle.ofLieAlgebroid L) :=
  ⟨AlmostLeibnizAlgebroid.ofLieAlgebroid L, fun u v ↦ eq_neg_of_add_eq_zero_right (by
    simpa only [AlmostLeibnizAlgebroid.ofLieAlgebroid_bracket, map_add, LinearMap.add_apply,
      L.bracket_self, zero_add, add_zero] using L.bracket_self (u + v))⟩
@[simp] theorem ofLieAlgebroid_bracket (L : TauCeti.LieAlgebroid I F V) (u v : Cₛ^∞⟮I; F, V⟯) :
    (ofLieAlgebroid L).bracket u v = L.bracket u v := by rw [ofLieAlgebroid]; rfl
end AlmostLieAlgebroid

section PreAlgebroids
variable [FiniteDimensional ℝ E]

/-- A pre-Leibniz algebroid (`dc7`, `ec21`) satisfying `ρ([u, v]_E) = [ρ(u), ρ(v)]`. -/
@[ext] structure PreLeibnizAlgebroid (A : AnchoredBundle I F V) extends
    AlmostLeibnizAlgebroid A where
  /-- Anchor bracket compatibility (`ec21`). -/
  anchor_bracket (u v : Cₛ^∞⟮I; F, V⟯) : A.anchorField (bracket u v) =
    (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v)

/-- A local pre-Leibniz algebroid: a `LocalAlmostLeibnizAlgebroid` satisfying `ec21`. -/
@[ext] structure LocalPreLeibnizAlgebroid (A : AnchoredBundle I F V) extends
    LocalAlmostLeibnizAlgebroid A where
  /-- Anchor bracket compatibility (`ec21`). -/
  anchor_bracket (u v : Cₛ^∞⟮I; F, V⟯) : A.anchorField (bracket u v) =
    (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v)
/-- Underlying `PreLeibnizAlgebroid` of a `LocalPreLeibnizAlgebroid`. -/
def LocalPreLeibnizAlgebroid.toPreLeibnizAlgebroid {A : AnchoredBundle I F V}
    (B : LocalPreLeibnizAlgebroid A) : PreLeibnizAlgebroid A :=
  ⟨B.toAlmostLeibnizAlgebroid, B.anchor_bracket⟩

/-- A pre-dull algebroid (`dc10`): an almost-dull algebroid satisfying `ec21`. -/
@[ext] structure PreDullAlgebroid (A : AnchoredBundle I F V) extends AlmostDullAlgebroid A where
  /-- Anchor bracket compatibility (`ec21`). -/
  anchor_bracket (u v : Cₛ^∞⟮I; F, V⟯) : A.anchorField (bracket u v) =
    (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v)
namespace PreDullAlgebroid
variable {A : AnchoredBundle I F V} (D : PreDullAlgebroid A)
/-- View a `PreDullAlgebroid` as a `PreLeibnizAlgebroid`. -/
def toPreLeibnizAlgebroid : PreLeibnizAlgebroid A :=
  ⟨D.toAlmostDullAlgebroid.toAlmostLeibnizAlgebroid, D.anchor_bracket⟩
@[simp] theorem toPreLeibnizAlgebroid_bracket :
    D.toPreLeibnizAlgebroid.bracket = D.bracket := by rw [toPreLeibnizAlgebroid]; simp
/-- View a `PreDullAlgebroid` as a `LocalPreLeibnizAlgebroid` with `locality = 0`. -/
def toLocalPreLeibnizAlgebroid : LocalPreLeibnizAlgebroid A :=
  ⟨D.toAlmostDullAlgebroid.toLocalAlmostLeibniz, D.anchor_bracket⟩
@[simp] theorem toLocalPreLeibnizAlgebroid_bracket :
    D.toLocalPreLeibnizAlgebroid.bracket = D.bracket := by rw [toLocalPreLeibnizAlgebroid]; simp
@[simp] theorem toLocalPreLeibnizAlgebroid_locality :
    D.toLocalPreLeibnizAlgebroid.locality = 0 := by rw [toLocalPreLeibnizAlgebroid]; simp
end PreDullAlgebroid

/-- A pre-Lie algebroid (`dc11`): an almost-Lie algebroid satisfying `ec21`. -/
@[ext] structure PreLieAlgebroid (A : AnchoredBundle I F V) extends AlmostLieAlgebroid A where
  /-- Anchor bracket compatibility (`ec21`). -/
  anchor_bracket (u v : Cₛ^∞⟮I; F, V⟯) : A.anchorField (bracket u v) =
    (TauCeti.LieAlgebroid.tangent I M).bracket (A.anchorField u) (A.anchorField v)
namespace PreLieAlgebroid
variable {A : AnchoredBundle I F V} (B : PreLieAlgebroid A)
/-- View a `PreLieAlgebroid` as a `PreLeibnizAlgebroid`. -/
def toPreLeibnizAlgebroid : PreLeibnizAlgebroid A :=
  ⟨B.toAlmostLieAlgebroid.toAlmostLeibnizAlgebroid, B.anchor_bracket⟩
/-- View a `PreLieAlgebroid` as a `PreDullAlgebroid`. -/
def toPreDullAlgebroid : PreDullAlgebroid A :=
  ⟨B.toAlmostLieAlgebroid.toAlmostDullAlgebroid, B.anchor_bracket⟩
/-- View a `PreLieAlgebroid` as a `LocalPreLeibnizAlgebroid` with `locality = 0`. -/
def toLocalPreLeibnizAlgebroid : LocalPreLeibnizAlgebroid A :=
  B.toPreDullAlgebroid.toLocalPreLeibnizAlgebroid
@[simp] theorem toLocalPreLeibnizAlgebroid_bracket :
    B.toLocalPreLeibnizAlgebroid.bracket = B.bracket := by
  rw [toLocalPreLeibnizAlgebroid]; simp [toPreDullAlgebroid]
@[simp] theorem toLocalPreLeibnizAlgebroid_locality :
    B.toLocalPreLeibnizAlgebroid.locality = 0 := by rw [toLocalPreLeibnizAlgebroid]; simp
end PreLieAlgebroid

/-- View any `TauCeti.LieAlgebroid` over a Hausdorff base as a `PreLieAlgebroid`. -/
def PreLieAlgebroid.ofLieAlgebroid [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (L : TauCeti.LieAlgebroid I F V) : PreLieAlgebroid (AnchoredBundle.ofLieAlgebroid L) :=
  ⟨AlmostLieAlgebroid.ofLieAlgebroid L, fun u v ↦ by
    have hfield (w : Cₛ^∞⟮I; F, V⟯) :
        (AnchoredBundle.ofLieAlgebroid L).anchorField w = L.anchorField w := by
      ext x; rw [AnchoredBundle.anchorField_apply, LieAlgebroid.anchorField_apply]
      exact tangentToPointDerivation_injective x (Derivation.ext fun (f : C^∞⟮I, M; ℝ⟯) ↦ by
        simpa [AnchoredBundle.anchorDeriv_apply, LieAlgebroid.anchorDeriv_apply] using
          congrArg (· x) (AnchoredBundle.anchorDeriv_ofLieAlgebroid L w f))
    rw [AlmostLieAlgebroid.ofLieAlgebroid_bracket, hfield, hfield, hfield]
    ext x; rw [LieAlgebroid.tangent_bracket_apply, LieAlgebroid.anchorField_apply]
    exact L.anchor_bracket u v x⟩
@[simp] theorem PreLieAlgebroid.ofLieAlgebroid_bracket [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] (L : TauCeti.LieAlgebroid I F V) (u v : Cₛ^∞⟮I; F, V⟯) :
    (PreLieAlgebroid.ofLieAlgebroid L).bracket u v = L.bracket u v := by
  rw [PreLieAlgebroid.ofLieAlgebroid]; rfl
/-- View any `TauCeti.LieAlgebroid` over a Hausdorff base as a `PreLeibnizAlgebroid`. -/
def PreLeibnizAlgebroid.ofLieAlgebroid [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (L : TauCeti.LieAlgebroid I F V) : PreLeibnizAlgebroid (AnchoredBundle.ofLieAlgebroid L) :=
  (PreLieAlgebroid.ofLieAlgebroid L).toPreLeibnizAlgebroid

/-- On any `LocalPreLeibnizAlgebroid`, `ρ(L(Df, u, v)) = 0` (`main.tex:502`). -/
theorem anchorField_locality_anchorCoboundary_eq_zero {A : AnchoredBundle I F V}
    (B : LocalPreLeibnizAlgebroid A) (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    A.anchorField (B.locality (A.anchorCoboundary f) u v) = 0 := by
  let L := TauCeti.LieAlgebroid.tangent I M
  have hanti (X Y) : L.bracket X Y = -L.bracket Y X :=
    (AlmostLieAlgebroid.ofLieAlgebroid L).bracket_antisymm X Y
  have had : L.anchorDeriv (A.anchorField v) f = A.anchorDeriv v f := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
      AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorField_apply]
  have h1 := B.anchor_bracket (f • u) v
  rw [B.bracket_smul_left, map_add, map_add, map_smul, map_smul, B.anchor_bracket u v,
    show L.bracket (A.anchorField (f • u)) (A.anchorField v) = -A.anchorDeriv v f •
      A.anchorField u + f • L.bracket (A.anchorField u) (A.anchorField v) by
      rw [map_smul, hanti (f • _), L.bracket_smul_right, had, hanti, smul_neg, neg_add, neg_neg,
        ← neg_smul, add_comm]] at h1
  exact add_left_cancel (by simpa only [add_zero] using h1)

section GermLocality
variable [T2Space M]
private def bumpFn {x₀ : M} (χ : SmoothBumpFunction I x₀) : C^∞⟮I, M; ℝ⟯ := ⟨χ, χ.contMDiff⟩
private lemma exists_bump_smul_sub_eq_zero {x₀ : M} {w w' : Cₛ^∞⟮I; F, V⟯}
    (hw : ∀ᶠ y in 𝓝 x₀, w y = w' y) :
    ∃ χ : SmoothBumpFunction I x₀, bumpFn χ • (w - w') = 0 := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hw).mem_iff.mp hw
  refine ⟨χ, ?_⟩; ext y
  simp only [ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  by_cases hy : χ y = 0
  · change χ y • (w y - w' y) = 0; rw [hy, zero_smul]
  · rw [hχ hy, sub_self, smul_zero]
/-- Germ locality of an `AlmostLeibnizAlgebroid` bracket in its second argument. -/
theorem almostLeibniz_bracket_eq_of_eventuallyEq_right {A : AnchoredBundle I F V}
    (B : AlmostLeibnizAlgebroid A) {x₀ : M} {u v v' : Cₛ^∞⟮I; F, V⟯}
    (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) : B.bracket u v x₀ = B.bracket u v' x₀ := by
  obtain ⟨χ, hzero⟩ := exists_bump_smul_sub_eq_zero (I := I) hv
  have h1 := congrArg (fun s : Cₛ^∞⟮I; F, V⟯ ↦ B.bracket u s x₀) hzero
  rw [B.bracket_smul_right, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.coe_sub, Pi.sub_apply, mem_of_mem_nhds hv,
    sub_self, smul_zero, zero_add, show bumpFn χ x₀ = 1 from χ.eq_one, one_smul, map_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply] at h1; exact sub_eq_zero.mp h1
/-- Germ locality of a `LocalAlmostLeibnizAlgebroid` bracket in its second argument. -/
theorem localAlmostLeibniz_bracket_eq_of_eventuallyEq_right {A : AnchoredBundle I F V}
    (B : LocalAlmostLeibnizAlgebroid A) {x₀ : M} {u v v' : Cₛ^∞⟮I; F, V⟯}
    (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) : B.bracket u v x₀ = B.bracket u v' x₀ :=
  almostLeibniz_bracket_eq_of_eventuallyEq_right B.toAlmostLeibnizAlgebroid hv
/-- Germ locality of a `LocalAlmostLeibnizAlgebroid` bracket in its first argument. -/
theorem localAlmostLeibniz_bracket_eq_of_eventuallyEq_left {A : AnchoredBundle I F V}
    (B : LocalAlmostLeibnizAlgebroid A) {x₀ : M} {u u' v : Cₛ^∞⟮I; F, V⟯}
    (hu : ∀ᶠ y in 𝓝 x₀, u y = u' y) : B.bracket u v x₀ = B.bracket u' v x₀ := by
  obtain ⟨χ, hzero⟩ := exists_bump_smul_sub_eq_zero (I := I) hu
  have hW : interior {y : M | χ y = 1} ∈ 𝓝 x₀ := interior_mem_nhds.mpr χ.eventuallyEq_one
  obtain ⟨ψ, hψW, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hW).mem_iff.mp hW
  have hψD : bumpFn ψ • A.anchorCoboundary (bumpFn χ) = 0 := by
    ext s y; rw [LinearMap.smul_apply, LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    change ψ y * A.anchorCoboundary (bumpFn χ) s y = 0
    by_cases hy : ψ y = 0
    · rw [hy, zero_mul]
    · have hχ1 : (bumpFn χ : M → ℝ) =ᶠ[𝓝 y] (1 : C^∞⟮I, M; ℝ⟯) :=
        Filter.eventually_of_mem (isOpen_interior.mem_nhds (hψW (subset_tsupport _ hy)))
          fun _ hz ↦ interior_subset hz
      rw [anchorCoboundary_apply, anchorDeriv_eq_of_eventuallyEq A rfl hχ1,
        anchorDeriv_one_right]; simp
  have hloc : B.locality (A.anchorCoboundary (bumpFn χ)) (u - u') v x₀ = 0 := by
    have h1 := congrArg (fun f : EOneForm I F V ↦ B.locality f (u - u') v x₀) hψD
    simpa [show bumpFn ψ x₀ = 1 from ψ.eq_one] using h1
  have h1 := congrArg (fun s : Cₛ^∞⟮I; F, V⟯ ↦ B.bracket s v x₀) hzero
  rw [B.bracket_smul_left, map_zero, LinearMap.zero_apply, ContMDiffSection.coe_zero,
    Pi.zero_apply, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_add,
    Pi.add_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, mem_of_mem_nhds hu, sub_self, smul_zero, zero_add,
    hloc, add_zero, show bumpFn χ x₀ = 1 from χ.eq_one, one_smul, map_sub, LinearMap.sub_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply] at h1; exact sub_eq_zero.mp h1
/-- Germ locality of a `LocalAlmostLeibnizAlgebroid` bracket in both arguments. -/
theorem localAlmostLeibniz_bracket_eq_of_eventuallyEq {A : AnchoredBundle I F V}
    (B : LocalAlmostLeibnizAlgebroid A) {x₀ : M} {u u' v v' : Cₛ^∞⟮I; F, V⟯}
    (hu : ∀ᶠ y in 𝓝 x₀, u y = u' y) (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) :
    B.bracket u v x₀ = B.bracket u' v' x₀ :=
  (localAlmostLeibniz_bracket_eq_of_eventuallyEq_left B hu).trans
    (localAlmostLeibniz_bracket_eq_of_eventuallyEq_right B hv)
end GermLocality
end PreAlgebroids

/-! ### 2. Anti-commutability and admissible connections (`pc1`, `cc1`, `dc3`–`dc4`) -/
section SymmPart
variable {A : AnchoredBundle I F V} (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V)
  (S : Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯ → Cₛ^∞⟮I; F, V⟯)
  (hadd : ∀ u v, B.bracket u v + B.bracket v u = S u v)
  (hsmul : ∀ f u v, S (f • u) v = f • S u v + L (A.anchorCoboundary f) u v)
/-- Sufficient symmetric-part condition for an almost-Leibniz algebroid to be local (`pc1`). -/
def localAlmostLeibniz_of_symmPart : LocalAlmostLeibnizAlgebroid A :=
  ⟨B, L, fun f u v ↦ by
    have h1 := eq_sub_of_add_eq (hadd (f • u) v); have h2 := sub_eq_of_eq_add (hadd u v).symm
    rw [h1, hsmul, B.bracket_smul_right, sub_add_eq_sub_sub, ← h2, smul_sub, neg_smul]; abel⟩
@[simp] theorem localAlmostLeibniz_of_symmPart_bracket :
    (localAlmostLeibniz_of_symmPart B L S hadd hsmul).bracket = B.bracket := by
  rw [localAlmostLeibniz_of_symmPart]
@[simp] theorem localAlmostLeibniz_of_symmPart_locality :
    (localAlmostLeibniz_of_symmPart B L S hadd hsmul).locality = L := by
  rw [localAlmostLeibniz_of_symmPart]
end SymmPart

section Admissible
variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]
/-- An anti-commutable almost-Leibniz algebroid `(E, ρ, [·, ·]_E, L, ∇)` (`dc3`). -/
@[ext] structure AntiCommutableAlmostLeibniz (A : AnchoredBundle I F V) where
  /-- The underlying almost-Leibniz algebroid. -/
  toAlmostLeibnizAlgebroid : AlmostLeibnizAlgebroid A
  /-- The locality operator `L`. -/
  locality : LocalityOp I F V
  /-- Distinguished admissible linear `E`-connection `∇`. -/
  conn : A.LinearEConn
  /-- Admissibility (`ec8`). -/
  admissible : ∀ u v : Cₛ^∞⟮I; F, V⟯,
    toAlmostLeibnizAlgebroid.bracket u v + toAlmostLeibnizAlgebroid.bracket v u =
      traceContractL locality conn u v + traceContractL locality conn v u

section AdmissibleAPI
variable {A : AnchoredBundle I F V} (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V)
  (conn : A.LinearEConn)
/-- Admissibility of `conn` for `(B, L)`: `[u, v]_E + [v, u]_E = ...` (`ec8`, `dc3`). -/
def IsAdmissibleConn : Prop :=
  ∀ u v : Cₛ^∞⟮I; F, V⟯,
    B.bracket u v + B.bracket v u = traceContractL L conn u v + traceContractL L conn v u
theorem isAdmissibleConn_iff :
    IsAdmissibleConn B L conn ↔ ∀ u v : Cₛ^∞⟮I; F, V⟯,
      B.bracket u v + B.bracket v u = traceContractL L conn u v + traceContractL L conn v u :=
  Iff.rfl
/-- Local-frame characterization of admissibility (`ec8`) at every point `x` and dual frame. -/
theorem isAdmissibleConn_iff_localFrame :
    IsAdmissibleConn B L conn ↔
      ∀ (x : M) {ι : Type} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯),
        (∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) →
        ∀ u v : Cₛ^∞⟮I; F, V⟯, (B.bracket u v + B.bracket v u) x =
          ∑ i, L (α i) (conn (X i) u) v x + ∑ i, L (α i) (conn (X i) v) u x := by
  refine ⟨fun h x ι _ α X hdual u v ↦ ?_, fun h u v ↦ ?_⟩
  · simpa only [ContMDiffSection.coe_add, Pi.add_apply, traceContractL_eq_sum_at L conn _ _ α X
      hdual] using congrArg (· x) (h u v)
  · ext x
    obtain ⟨n, _, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x
    simpa only [ContMDiffSection.coe_add, Pi.add_apply,
      traceContractL_eq_sum_at L conn _ _ α X (fun s ↦ hdual x hxU s)] using
      h x α X (fun s ↦ hdual x hxU s) u v
/-- If `conn` is admissible for `(B, L)`, then `(B, L)` is local (`cc1`). -/
def localAlmostLeibniz_of_admissible (h : IsAdmissibleConn B L conn) :
    LocalAlmostLeibnizAlgebroid A :=
  localAlmostLeibniz_of_symmPart B L
    (fun u v ↦ traceContractL L conn u v + traceContractL L conn v u) h fun f u v ↦ by
      rw [traceContractL_smul_first, traceContractL_smul_second, smul_add]; abel
@[simp] theorem localAlmostLeibniz_of_admissible_bracket (h : IsAdmissibleConn B L conn) :
    (localAlmostLeibniz_of_admissible B L conn h).bracket = B.bracket := by
  rw [localAlmostLeibniz_of_admissible]; exact localAlmostLeibniz_of_symmPart_bracket _ _ _ h _
@[simp] theorem localAlmostLeibniz_of_admissible_locality (h : IsAdmissibleConn B L conn) :
    (localAlmostLeibniz_of_admissible B L conn h).locality = L := by
  rw [localAlmostLeibniz_of_admissible]; exact localAlmostLeibniz_of_symmPart_locality _ _ _ h _
end AdmissibleAPI

variable {A : AnchoredBundle I F V}
/-- Every `AntiCommutableAlmostLeibniz` gives a `LocalAlmostLeibnizAlgebroid` (`cc1`). -/
def AntiCommutableAlmostLeibniz.toLocalAlmostLeibniz (AC : AntiCommutableAlmostLeibniz A) :
    LocalAlmostLeibnizAlgebroid A :=
  localAlmostLeibniz_of_admissible AC.toAlmostLeibnizAlgebroid AC.locality AC.conn AC.admissible
/-- Every `TauCeti.LieAlgebroid` with any `conn` is anti-commutable with `L = 0`. -/
def AntiCommutableAlmostLeibniz.ofLieAlgebroid (L : TauCeti.LieAlgebroid I F V)
    (conn : (AnchoredBundle.ofLieAlgebroid L).LinearEConn) :
    AntiCommutableAlmostLeibniz (AnchoredBundle.ofLieAlgebroid L) :=
  ⟨AlmostLeibnizAlgebroid.ofLieAlgebroid L, 0, conn, fun u v ↦ by
    have ha : L.bracket u v = -L.bracket v u :=
      (AlmostLieAlgebroid.ofLieAlgebroid L).bracket_antisymm u v
    simp only [AlmostLeibnizAlgebroid.ofLieAlgebroid_bracket, traceContractL_zero_L, add_zero]
    rw [ha, neg_add_cancel]⟩
section ConnEquiv
variable (L : LocalityOp I F V)
/-- Equivalence relation `conn ~_L conn'` on linear `E`-connections (`ec9`, `dc4`). -/
def ConnAdmissibleEquiv (conn conn' : A.LinearEConn) : Prop :=
  ∀ u v : Cₛ^∞⟮I; F, V⟯, traceContractL L conn u v - traceContractL L conn' u v =
    -(traceContractL L conn v u - traceContractL L conn' v u)
/-- Local-frame form of `ConnAdmissibleEquiv` in terms of `connDiff` (`ec9`–`ec10`). -/
theorem connAdmissibleEquiv_iff_connDiff (conn conn' : A.LinearEConn) :
    ConnAdmissibleEquiv L conn conn' ↔
      ∀ (x : M) {ι : Type} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯),
        (∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) →
        ∀ u v : Cₛ^∞⟮I; F, V⟯,
          ∑ i, L (α i) (AnchoredBundle.connDiff conn conn' (X i) u) v x =
            -∑ i, L (α i) (AnchoredBundle.connDiff conn conn' (X i) v) u x := by
  refine ⟨fun h x ι _ α X hdual u v ↦ ?_, fun h u v ↦ ?_⟩
  · simpa only [ContMDiffSection.coe_neg, Pi.neg_apply,
      traceContractL_sub_eq_sum_connDiff L conn conn' _ _ α X hdual] using congrArg (· x) (h u v)
  · ext x
    obtain ⟨n, _, _, hxU, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x
    have hx := h x α X (fun s ↦ hdual x hxU s) u v
    rw [← traceContractL_sub_eq_sum_connDiff L conn conn' u v α X (fun s ↦ hdual x hxU s),
      ← traceContractL_sub_eq_sum_connDiff L conn conn' v u α X (fun s ↦ hdual x hxU s)] at hx
    simpa only [ContMDiffSection.coe_neg, Pi.neg_apply] using hx
/-- `ConnAdmissibleEquiv L` is an equivalence relation on `A.LinearEConn` (`dc4`). -/
theorem equivalence_connAdmissibleEquiv :
    Equivalence (ConnAdmissibleEquiv (A := A) L) where
  refl conn u v := by simp
  symm {conn₁ conn₂} h u v := by
    rw [← neg_sub (traceContractL L conn₁ u v), h u v, neg_neg, neg_sub]
  trans {conn₁ conn₂ conn₃} h₁₂ h₂₃ u v := by
    rw [← sub_add_sub_cancel (traceContractL L conn₁ u v) (traceContractL L conn₂ u v),
      h₁₂ u v, h₂₃ u v, ← neg_add, sub_add_sub_cancel]
end ConnEquiv
/-- Admissibility is preserved along `ConnAdmissibleEquiv L` (`main.tex:285`). -/
theorem isAdmissibleConn_congr (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V)
    {conn conn' : A.LinearEConn} (h : IsAdmissibleConn B L conn) :
    IsAdmissibleConn B L conn' ↔ ConnAdmissibleEquiv L conn conn' :=
  ⟨fun h' u v ↦ eq_neg_of_add_eq_zero_left
      (by simpa only [sub_add_sub_comm] using sub_eq_zero.mpr ((h u v).symm.trans (h' u v))),
    fun heq u v ↦ by rw [h u v]; exact sub_eq_zero.mp (by
      simpa only [sub_add_sub_comm] using add_eq_zero_iff_eq_neg.mpr (heq u v))⟩
end Admissible

section CoeffDefs
variable {ι : Type*}
/-- `E`-connection coefficients `\Gamma(\nabla)^a_{b c}` (`ec3`). -/
def eConnCoeff {A : AnchoredBundle I F V} (conn : A.LinearEConn) (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a b c : ι) : ℝ := α a (conn (X b) (X c)) x
theorem eConnCoeff_def {A : AnchoredBundle I F V} (conn : A.LinearEConn) (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a b c : ι) :
    eConnCoeff conn α X x a b c = α a (conn (X b) (X c)) x := by rw [eConnCoeff]
/-- `E`-anholonomy coefficients `\gamma^a_{b c} := \langle e^a, [X_b, X_c]_E \rangle` (`dc1`). -/
def eAnholonomyCoeff {A : AnchoredBundle I F V} (B : AlmostLeibnizAlgebroid A)
    (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a b c : ι) : ℝ := α a (B.bracket (X b) (X c)) x
theorem eAnholonomyCoeff_def {A : AnchoredBundle I F V} (B : AlmostLeibnizAlgebroid A)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a b c : ι) :
    eAnholonomyCoeff B α X x a b c = α a (B.bracket (X b) (X c)) x := by rw [eAnholonomyCoeff]
omit [IsManifold I ∞ M] in
/-- Locality operator components `L^{a d}_{e c} := \langle e^a, L(e^d, X_e, X_c) \rangle`. -/
def localityCoeff (L : LocalityOp I F V) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a d e c : ι) : ℝ := α a (L (α d) (X e) (X c)) x
omit [IsManifold I ∞ M] in
theorem localityCoeff_def (L : LocalityOp I F V) (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a d e c : ι) :
    localityCoeff L α X x a d e c = α a (L (α d) (X e) (X c)) x := by rw [localityCoeff]
end CoeffDefs

/-! ### 3. Affine map `^A \mathfrak{T}`, modified bracket, `E`-torsion, `pc1b`, `pc2`, `cc2` -/
section AffineBracket
variable {A : AnchoredBundle I F V} (conn : A.LinearEConn) (L : LocalityOp I F V)
  (A_op : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
  (hleft : ∀ (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯),
    A_op (f • u) v = L (A.anchorCoboundary f) u v + f • A_op u v)
  (hright : ∀ (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯), A_op u (f • v) = f • A_op u v)
/-- Affine map `^A \mathfrak{T}` from `∇` and `A_op` satisfying `ec12` (`ec11`–`ec12`). -/
def bracketFromConn : LocalAlmostLeibnizAlgebroid A where
  bracket := LinearMap.mk₂ ℝ (fun u v ↦ conn u v - conn v u + A_op u v)
    (fun _ _ _ ↦ by simp [EConn.map_add_right]; abel)
    (fun _ _ _ ↦ by simp [smul_add, smul_sub])
    (fun _ _ _ ↦ by simp [EConn.map_add_right]; abel)
    (fun _ _ _ ↦ by simp [smul_add, smul_sub])
  bracket_smul_right u v f := by
    simp only [LinearMap.mk₂_apply, conn.leibniz, EConn.map_smul_left, hright, smul_add,
      smul_sub]; abel
  locality := L
  bracket_smul_left f u v := by
    simp only [LinearMap.mk₂_apply, EConn.map_smul_left, conn.leibniz, hleft, smul_add, smul_sub,
      neg_smul]; abel
@[simp] theorem bracketFromConn_bracket (u v : Cₛ^∞⟮I; F, V⟯) :
    (bracketFromConn conn L A_op hleft hright).bracket u v = conn u v - conn v u + A_op u v := by
  dsimp only [bracketFromConn, LinearMap.mk₂_apply]
@[simp] theorem bracketFromConn_locality :
    (bracketFromConn conn L A_op hleft hright).locality = L := by rw [bracketFromConn]
/-- Symmetric part `S(u, v) = A(u, v) + A(v, u)` of `bracketFromConn` (`ec18`). -/
theorem bracketFromConn_add_symm (u v : Cₛ^∞⟮I; F, V⟯) :
    (bracketFromConn conn L A_op hleft hright).bracket u v +
      (bracketFromConn conn L A_op hleft hright).bracket v u = A_op u v + A_op v u := by
  simp only [bracketFromConn_bracket]; abel
end AffineBracket

section WithFrame
variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

private lemma traceContractL_const_smul_second (L : LocalityOp I F V) (conn : A.LinearEConn)
    (c : ℝ) (u v : Cₛ^∞⟮I; F, V⟯) :
    traceContractL L conn u (c • v) = c • traceContractL L conn u v := by
  rw [← IsScalarTower.algebraMap_smul C^∞⟮I, M; ℝ⟯ c v, traceContractL_smul_second,
    IsScalarTower.algebraMap_smul]
/-- Germ locality of `traceContractL L conn u v` in `(u, v)`. -/
theorem traceContractL_eq_of_eventuallyEq (L : LocalityOp I F V) (conn : A.LinearEConn) {x₀ : M}
    {u u' v v' : Cₛ^∞⟮I; F, V⟯} (hu : ∀ᶠ y in 𝓝 x₀, u y = u' y) (hv : v x₀ = v' x₀) :
    traceContractL L conn u v x₀ = traceContractL L conn u' v' x₀ := by
  obtain ⟨n, _, _, hx₀U, X, α, hdual, -⟩ := exists_local_dual_frame (I := I) (F := F) (V := V) x₀
  rw [traceContractL_eq_sum_at L conn u v α X (fun s ↦ hdual x₀ hx₀U s),
    traceContractL_eq_sum_at L conn u' v' α X (fun s ↦ hdual x₀ hx₀U s)]
  exact Finset.sum_congr rfl fun i _ ↦
    trilinear_L_eq_of_pointwise_eq L rfl (eConn_eq_of_eventuallyEq_right conn hu) hv

section BracketTC
variable (L : LocalityOp I F V) (conn : A.LinearEConn)
/-- The `^A \mathfrak{T}` bracket with `A_op = traceContractL L conn` (`ec11`, `ec18`). -/
def bracketFromConnTraceContract : LocalAlmostLeibnizAlgebroid A :=
  bracketFromConn conn L
    (LinearMap.mk₂ ℝ (traceContractL L conn) (traceContractL_add_first L conn)
      (traceContractL_const_smul_first L conn) (traceContractL_add_second L conn)
      (traceContractL_const_smul_second L conn))
    (traceContractL_smul_first L conn) (traceContractL_smul_second L conn)
@[simp] theorem bracketFromConnTraceContract_bracket (u v : Cₛ^∞⟮I; F, V⟯) :
    (bracketFromConnTraceContract L conn).bracket u v =
      conn u v - conn v u + traceContractL L conn u v := by
  dsimp only [bracketFromConnTraceContract, bracketFromConn, LinearMap.mk₂_apply]; rfl
/-- Any `conn` is admissible for `bracketFromConnTraceContract L conn` (`ec18`). -/
theorem isAdmissibleConn_bracketFromConnTraceContract :
    IsAdmissibleConn (bracketFromConnTraceContract L conn).toAlmostLeibnizAlgebroid L conn := by
  rw [isAdmissibleConn_iff]; intro u v; simp only [bracketFromConnTraceContract_bracket]; abel
/-- Any `(L, conn)` yields an `AntiCommutableAlmostLeibniz A` via `^A \mathfrak{T}` (`ec18`). -/
def AntiCommutableAlmostLeibniz.ofConn : AntiCommutableAlmostLeibniz A :=
  ⟨(bracketFromConnTraceContract L conn).toAlmostLeibnizAlgebroid, L, conn,
    isAdmissibleConn_bracketFromConnTraceContract L conn⟩
end BracketTC

section ModifiedBracketSec
variable (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V) (conn : A.LinearEConn)
/-- The modified bracket `[u, v]_E^\nabla := [u, v]_E - L(e^a, \nabla_{X_a} u, v)` (`ec14`). -/
def modifiedBracket : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ ℝ (fun u v ↦ B.bracket u v - traceContractL L conn u v)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, traceContractL_add_first]; abel)
    (fun _ _ _ ↦ by simp [traceContractL_const_smul_first, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, traceContractL_add_second]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, traceContractL_const_smul_second, smul_sub])
@[simp] theorem modifiedBracket_apply (u v : Cₛ^∞⟮I; F, V⟯) :
    modifiedBracket B L conn u v = B.bracket u v - traceContractL L conn u v := by
  rw [modifiedBracket]; rfl
theorem modifiedBracket_smul_right (u v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    modifiedBracket B L conn u (f • v) =
      A.anchorDeriv u f • v + f • modifiedBracket B L conn u v := by
  rw [modifiedBracket_apply, B.bracket_smul_right, traceContractL_smul_second,
    modifiedBracket_apply, smul_sub]; abel
/-- Anti-symmetry of `modifiedBracket B L conn` characterizes admissibility of `conn` (`pc2`). -/
theorem modifiedBracket_antisymm_iff :
    (∀ u v, modifiedBracket B L conn u v = -modifiedBracket B L conn v u) ↔
      IsAdmissibleConn B L conn := by
  refine ⟨fun h u v ↦ eq_of_sub_eq_zero ?_, fun h u v ↦ ?_⟩
  · have huv := h u v; simp only [modifiedBracket_apply] at huv
    rw [← add_neg_cancel (B.bracket v u - traceContractL L conn v u)]; nth_rw 1 [← huv]; abel
  · simp only [modifiedBracket_apply]
    exact eq_neg_of_add_eq_zero_left
      (by rw [← sub_self (B.bracket u v + B.bracket v u)]; nth_rw 2 [h u v]; abel)
end ModifiedBracketSec

/-- Germ locality of `modifiedBracket`. -/
theorem modifiedBracket_eq_of_eventuallyEq (B : LocalAlmostLeibnizAlgebroid A)
    (L : LocalityOp I F V) (conn : A.LinearEConn) {x₀ : M} {u u' v v' : Cₛ^∞⟮I; F, V⟯}
    (hu : ∀ᶠ y in 𝓝 x₀, u y = u' y) (hv : ∀ᶠ y in 𝓝 x₀, v y = v' y) :
    modifiedBracket B.toAlmostLeibnizAlgebroid L conn u v x₀ =
      modifiedBracket B.toAlmostLeibnizAlgebroid L conn u' v' x₀ := by
  simp only [modifiedBracket_apply, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [localAlmostLeibniz_bracket_eq_of_eventuallyEq B hu hv,
    traceContractL_eq_of_eventuallyEq L conn hu (mem_of_mem_nhds hv)]

section TorsionAndModified
variable (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
theorem modifiedBracket_smul_left (f : C^∞⟮I, M; ℝ⟯) (u v : Cₛ^∞⟮I; F, V⟯) :
    modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn (f • u) v =
      -A.anchorDeriv v f • u +
        f • modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v := by
  rw [modifiedBracket_apply, B.bracket_smul_left, traceContractL_smul_first,
    modifiedBracket_apply, smul_sub]; abel
/-- `C^∞`-bilinear `E`-torsion `T(\nabla)(u, v) := \nabla_u v - \nabla_v u - [u, v]_E^\nabla`
(`ec13`, `ec15`). -/
def eTorsionOp : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ :=
  LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u v ↦ conn u v - conn v u - modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v)
    (fun _ _ _ ↦ by simp [EConn.map_add_right]; abel)
    (fun _ _ _ ↦ by
      rw [EConn.map_smul_left, conn.leibniz, modifiedBracket_smul_left, neg_smul]
      simp only [smul_sub]; abel)
    (fun _ _ _ ↦ by rw [EConn.map_add_right, EConn.map_add_left, map_add]; abel)
    (fun _ _ _ ↦ by
      rw [conn.leibniz, EConn.map_smul_left, modifiedBracket_smul_right]
      simp only [smul_sub]; abel)
@[simp] theorem eTorsionOp_apply (u v : Cₛ^∞⟮I; F, V⟯) : eTorsionOp B conn u v =
    conn u v - conn v u - modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v := by
  rw [eTorsionOp]; rfl
/-- Unmodified form of `E`-torsion (`ec13`). -/
theorem eTorsionOp_eq_unmodified (u v : Cₛ^∞⟮I; F, V⟯) :
    eTorsionOp B conn u v =
      conn u v - conn v u - B.bracket u v + traceContractL B.locality conn u v := by
  rw [eTorsionOp_apply, modifiedBracket_apply]; abel
/-- An `E`-torsion-free linear `E`-connection must be admissible (`pc1b`). -/
theorem isAdmissibleConn_of_eTorsion_eq_zero (hT : eTorsionOp B conn = 0) :
    IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn := fun u v ↦ by
  have hs := congrArg₂ (· + ·) (congrArg (fun T ↦ T u v) hT) (congrArg (fun T ↦ T v u) hT)
  simp only [LinearMap.zero_apply, eTorsionOp_apply, modifiedBracket_apply, add_zero] at hs
  exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hs]; abel)
/-- Modified bracket of a `LocalAlmostLeibnizAlgebroid` is an `AlmostDullAlgebroid` (`pc2`). -/
def modifiedAlmostDull : AlmostDullAlgebroid A :=
  ⟨modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn, fun f₁ f₂ u v ↦ by
    rw [modifiedBracket_smul_left, AnchoredBundle.anchorDeriv_smul_left,
      modifiedBracket_smul_right, smul_add, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]; abel⟩
@[simp] theorem modifiedAlmostDull_bracket : (modifiedAlmostDull B conn).bracket =
    modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn := by rw [modifiedAlmostDull]
/-- For an admissible `conn`, the modified bracket forms an `AlmostLieAlgebroid` (`pc2`). -/
def modifiedAlmostLie (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    AlmostLieAlgebroid A :=
  ⟨(modifiedAlmostDull B conn).toAlmostLeibnizAlgebroid,
    (modifiedBracket_antisymm_iff B.toAlmostLeibnizAlgebroid B.locality conn).2 h⟩
@[simp] theorem modifiedAlmostLie_bracket
    (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    (modifiedAlmostLie B conn h).bracket =
      modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn := by rw [modifiedAlmostLie]; simp
/-- For an admissible linear `E`-connection `∇`, `T(∇)` is anti-symmetric (`cc2`, `ec20`). -/
theorem eTorsionOp_skew (h : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u v : Cₛ^∞⟮I; F, V⟯) : eTorsionOp B conn u v = -eTorsionOp B conn v u := by
  rw [eTorsionOp_apply, eTorsionOp_apply, (modifiedBracket_antisymm_iff _ _ _).2 h u v]; abel
end TorsionAndModified

/-! ### Local-frame component formulas (`ec3`, `ec16`, `ec17`, `ec19b`) -/
section LocalFrame
variable {ι : Type*}
/-- Modified anholonomy `\gamma(\nabla)^a_{b c}` (`ec16`). -/
def modAnholonomyCoeff (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V)
    (conn : A.LinearEConn) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c : ι) : ℝ := α a (modifiedBracket B L conn (X b) (X c)) x
theorem modAnholonomyCoeff_def (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V)
    (conn : A.LinearEConn) (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c : ι) :
    modAnholonomyCoeff B L conn α X x a b c = α a (modifiedBracket B L conn (X b) (X c)) x := by
  rw [modAnholonomyCoeff]
/-- `E`-torsion components `T(\nabla)^a_{b c}` (`ec17`). -/
def eTorsionCoeff (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (x : M) (a b c : ι) : ℝ := α a (eTorsionOp B conn (X b) (X c)) x
theorem eTorsionCoeff_def (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯) (x : M) (a b c : ι) :
    eTorsionCoeff B conn α X x a b c = α a (eTorsionOp B conn (X b) (X c)) x := by
  rw [eTorsionCoeff]
/-- Local-frame expansion of `traceContractL L conn (X_b) (X_c)`. -/
theorem traceContractL_coeff_localFrame (L : LocalityOp I F V) (conn : A.LinearEConn) {x : M}
    [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) (a b c : ι) :
    α a (traceContractL L conn (X b) (X c)) x =
      ∑ d : ι, ∑ e : ι, eConnCoeff conn α X x e d b * localityCoeff L α X x a d e c := by
  have htr : traceContractL L conn (X b) (X c) x =
      (∑ d : ι, L (α d) (conn (X d) (X b)) (X c)) x := by
    rw [traceContractL_eq_sum_at L conn (X b) (X c) α X hdual, section_sum_apply]
  rw [eOneForm_eq_of_section_eq (α a) htr, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let f (e : ι) : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const (α e (conn (X d) (X b)) x)
  have hconn : conn (X d) (X b) x = (∑ e : ι, f e • X e) x := by
    rw [section_sum_apply, hdual (conn (X d) (X b))]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [ContMDiffSection.smul_apply]; rfl
  have hL : L (α d) (conn (X d) (X b)) (X c) x = (∑ e : ι, f e • L (α d) (X e) (X c)) x := by
    simpa only [LinearMap.flip_apply, map_sum, LinearMap.map_smul, LinearMap.smul_apply,
      section_sum_apply] using sectionLinear_eq_of_section_eq ((L (α d)).flip (X c)) hconn
  rw [eOneForm_eq_of_section_eq (α a) hL, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]; rfl
/-- Local-frame formula for modified anholonomy coefficients (`ec16`). -/
theorem modAnholonomyCoeff_localFrame (B : AlmostLeibnizAlgebroid A) (L : LocalityOp I F V)
    (conn : A.LinearEConn) {x : M} [Fintype ι] (α : ι → EOneForm I F V)
    (X : ι → Cₛ^∞⟮I; F, V⟯) (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x)
    (a b c : ι) :
    modAnholonomyCoeff B L conn α X x a b c = eAnholonomyCoeff B α X x a b c -
      ∑ d : ι, ∑ e : ι, eConnCoeff conn α X x e d b * localityCoeff L α X x a d e c := by
  rw [modAnholonomyCoeff_def, modifiedBracket_apply, map_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
    traceContractL_coeff_localFrame L conn α X hdual, eAnholonomyCoeff_def]
/-- Local-frame component formulas for `E`-torsion (`ec17`). -/
theorem eTorsionCoeff_localFrame (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    {x : M} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) (a b c : ι) :
    eTorsionCoeff B conn α X x a b c = eConnCoeff conn α X x a b c -
        eConnCoeff conn α X x a c b -
        modAnholonomyCoeff B.toAlmostLeibnizAlgebroid B.locality conn α X x a b c ∧
      eTorsionCoeff B conn α X x a b c = eConnCoeff conn α X x a b c -
        eConnCoeff conn α X x a c b - eAnholonomyCoeff B.toAlmostLeibnizAlgebroid α X x a b c +
        ∑ d : ι, ∑ e : ι,
          eConnCoeff conn α X x e d b * localityCoeff B.locality α X x a d e c := by
  constructor
  · simp only [eTorsionCoeff_def, eTorsionOp_apply, map_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
      eConnCoeff_def, modAnholonomyCoeff_def]
  · simp only [eTorsionCoeff_def, eTorsionOp_apply, map_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
      eConnCoeff_def, ← modAnholonomyCoeff_def,
      modAnholonomyCoeff_localFrame B.toAlmostLeibnizAlgebroid B.locality conn α X hdual]; ring
/-- Local-frame decomposition of anholonomy coefficients when `conn'` is admissible and
`traceContractL L conn'` is symmetric (`ec19b`, with corrected contraction indices). -/
theorem anholonomyCoeff_decomp_of_symm_contraction (B : AlmostLeibnizAlgebroid A)
    (L : LocalityOp I F V) (conn' : A.LinearEConn) (hadm : IsAdmissibleConn B L conn')
    (hsymm : ∀ u v : Cₛ^∞⟮I; F, V⟯, traceContractL L conn' u v = traceContractL L conn' v u)
    {x : M} [Fintype ι] (α : ι → EOneForm I F V) (X : ι → Cₛ^∞⟮I; F, V⟯)
    (hdual : ∀ s : Cₛ^∞⟮I; F, V⟯, s x = ∑ i, (α i s x) • X i x) (a b c : ι) :
    eAnholonomyCoeff B α X x a b c = modAnholonomyCoeff B L conn' α X x a b c +
        ∑ d : ι, ∑ e : ι, eConnCoeff conn' α X x e d b * localityCoeff L α X x a d e c ∧
      modAnholonomyCoeff B L conn' α X x a b c = -modAnholonomyCoeff B L conn' α X x a c b ∧
      (∑ d : ι, ∑ e : ι, eConnCoeff conn' α X x e d b * localityCoeff L α X x a d e c) =
        ∑ d : ι, ∑ e : ι, eConnCoeff conn' α X x e d c * localityCoeff L α X x a d e b :=
  ⟨by have hm := modAnholonomyCoeff_localFrame B L conn' α X hdual a b c; linarith,
   by have hanti := (modifiedBracket_antisymm_iff B L conn').2 hadm (X b) (X c)
      rw [modAnholonomyCoeff_def, hanti, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply,
        modAnholonomyCoeff_def],
   by rw [← traceContractL_coeff_localFrame L conn' α X hdual a b c,
        ← traceContractL_coeff_localFrame L conn' α X hdual a c b, hsymm (X b) (X c)]⟩
end LocalFrame
end WithFrame
end Papers.arxiv_2108_10199
