module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh,
   Xianfu Wang, "Projecting onto rectangular matrices with prescribed row and column sums",
   arXiv:2105.12222 (v3), https://arxiv.org/abs/2105.12222. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Foundations for Projection onto Hilbert–Schmidt Operators with Prescribed Marginals

General real Hilbert-space preliminaries for the formalization of Bauschke, Singh, and Wang,
*Projecting onto rectangular matrices with prescribed row and column sums* (`arXiv:2105.12222`):

1. **Least-squares affine projection via Moore–Penrose inverse** (Proposition 1.1): for a
closed-range bounded linear operator $A : X \to Y$ between real
   Hilbert spaces, $b \in Y$, $\bar b = P_{\mathrm{ran}\,A} b$, and $C = A^{-1}(\bar b)$,
   the metric projection onto $C$ satisfies $P_C x = x - A^\dagger(A x - b)$.
2. **Adjoint and rank-one operators in `TauCeti.HilbertSchmidtOp ℝ X Y`**:
   - The Hilbert-space adjoint `adjointHS : HilbertSchmidtOp ℝ X Y ≃ₗᵢ[ℝ] HilbertSchmidtOp ℝ Y X`,
   - Rank-one outer products `hsRankOne v u : HilbertSchmidtOp ℝ X Y` acting by
     $x \mapsto \langle u, x \rangle v$, matching the paper's $(v \otimes u)$ convention,
   - Adjoint formula `(hsRankOne v u).adjointHS = hsRankOne u v`,
   - Projection identity `hsRankOne u u = ‖u‖² • P_{ℝ u}`,
   - Auxiliary non-vanishing denominator function `auxDelta`.

## Main declarations

- `preimage_starProjection_range_nonempty`,
  `isClosed_preimage_starProjection_range`,
  `convex_preimage_starProjection_range`,
  `metricProj_preimage_starProjection_range`:
  Proposition 1.1.
- `adjointHS`, `toContinuousLinearMap_adjointHS`,
  `adjointHS_adjointHS`: Hilbert-space adjoint isometry on
  `TauCeti.HilbertSchmidtOp ℝ X Y`.
- `hsRankOne`, `hsRankOne_apply`,
  `adjointHS_hsRankOne`,
  `toContinuousLinearMap_hsRankOne_self`,
  `norm_hsRankOne`, `inner_hsRankOne_right`:
  rank-one Hilbert–Schmidt operator API.
- `auxDelta`, `auxDelta_of_ne_zero`,
  `auxDelta_zero`: the auxiliary denominator function `\label{e:auxf}`.

## Source correspondence

- `\label{p:210416a}` (Proposition 1.1):
  `metricProj_preimage_starProjection_range`.
- `\label{e:210413a}`, `\label{e:210419a}`:
  `toContinuousLinearMap_adjointHS_hsRankOne_apply`,
  `adjointHS_hsRankOne`.
- `\label{e:210419b}`:
  `toContinuousLinearMap_hsRankOne_self`.
- `\label{e:auxf}`: `auxDelta`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2105_12222

/-! ### Proposition 1.1: Affine least-squares projection via the Moore–Penrose inverse -/

section AffineLeastSquares

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For a closed-range bounded linear operator `A : X →L[ℝ] Y` and `b : Y`, the least-squares
solution fiber `A ⁻¹' {A.range.starProjection b}` is nonempty. -/
theorem preimage_starProjection_range_nonempty (A : X →L[ℝ] Y)
    (hA : IsClosed (A.range : Set Y)) [A.range.HasOrthogonalProjection] (b : Y) :
    (A ⁻¹' {A.range.starProjection b}).Nonempty :=
  ⟨A.moorePenrose hA b, A.apply_moorePenrose_eq_starProjection hA b⟩

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The least-squares solution fiber `A ⁻¹' {A.range.starProjection b}` is closed. -/
theorem isClosed_preimage_starProjection_range (A : X →L[ℝ] Y)
    [A.range.HasOrthogonalProjection] (b : Y) :
    IsClosed (A ⁻¹' {A.range.starProjection b}) :=
  isClosed_singleton.preimage A.continuous

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The least-squares solution fiber `A ⁻¹' {A.range.starProjection b}` is convex. -/
theorem convex_preimage_starProjection_range (A : X →L[ℝ] Y)
    [A.range.HasOrthogonalProjection] (b : Y) :
    Convex ℝ (A ⁻¹' {A.range.starProjection b}) := by
  intro x₁ hx₁ x₂ hx₂ a₁ a₂ _ _ hsum
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂ ⊢
  rw [map_add, map_smul, map_smul, hx₁, hx₂, ← add_smul, hsum, one_smul]

/-- **Least-squares affine projection formula**: for a continuous linear operator `A : X →L[ℝ] Y`
with closed range between real Hilbert spaces, `b : Y`, `b̄ = P_{ran A} b`, and
`C = A ⁻¹' {b̄}`, the metric projection onto `C` is given for every `x : X` by
`P_C x = x - A† (A x - b)`. -/
theorem metricProj_preimage_starProjection_range (A : X →L[ℝ] Y)
    (hA : IsClosed (A.range : Set Y)) [A.range.HasOrthogonalProjection] (b : Y) (x : X) :
    Optimization.metricProj (A ⁻¹' {A.range.starProjection b}) x =
      x - A.moorePenrose hA (A x - b) := by
  set C : Set X := A ⁻¹' {A.range.starProjection b}
  have hne : C.Nonempty := preimage_starProjection_range_nonempty A hA b
  have hcl : IsClosed C := isClosed_preimage_starProjection_range A b
  have hcv : Convex ℝ C := convex_preimage_starProjection_range A b
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hcv]
  set p : X := x - A.moorePenrose hA (A x - b)
  have hAp : A p = A.range.starProjection b := by
    dsimp only [p]
    have hAx : A (A.moorePenrose hA (A x)) = A x :=
      A.apply_moorePenrose_of_mem_range hA ⟨x, rfl⟩
    rw [map_sub, map_sub, map_sub, hAx, A.apply_moorePenrose_eq_starProjection hA b]
    abel
  have hmp_sub : A.moorePenrose hA (A x - b) ∈ A.kerᗮ :=
    A.moorePenrose_apply_mem_ker_orthogonal hA (A x - b)
  refine ⟨hAp, ?_⟩
  intro y hy
  have hdiff_ker : y - p ∈ A.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hy' : A y = A.range.starProjection b := hy
    rw [hy', hAp, sub_self]
  have hxp : x - p = A.moorePenrose hA (A x - b) := by dsimp only [p]; abel
  rw [hxp]
  exact le_of_eq ((Submodule.mem_orthogonal' _ _).mp hmp_sub (y - p) hdiff_ker)

end AffineLeastSquares

/-! ### Adjoint and rank-one operators on `TauCeti.HilbertSchmidtOp ℝ X Y` -/

section HilbertSchmidtAPI

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- The Hilbert-space adjoint on real Hilbert–Schmidt operators, bundled as a linear isometric
equivalence `HilbertSchmidtOp ℝ X Y ≃ₗᵢ[ℝ] HilbertSchmidtOp ℝ Y X`. -/
def adjointHS :
    TauCeti.HilbertSchmidtOp ℝ X Y ≃ₗᵢ[ℝ] TauCeti.HilbertSchmidtOp ℝ Y X where
  toLinearEquiv :=
    { toFun T := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt T.toContinuousLinearMap.adjoint
        T.isHilbertSchmidt_toContinuousLinearMap.adjoint
      invFun S := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt S.toContinuousLinearMap.adjoint
        S.isHilbertSchmidt_toContinuousLinearMap.adjoint
      map_add' S T := by ext y; simp
      map_smul' c T := by ext y; simp
      left_inv T := by ext x; simp
      right_inv S := by ext y; simp }
  norm_map' T := by
    change ‖TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt T.toContinuousLinearMap.adjoint
        T.isHilbertSchmidt_toContinuousLinearMap.adjoint‖ = ‖T‖
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- Definitional formula for the underlying bounded operator of `adjointHS`. -/
@[simp, grind =]
theorem toContinuousLinearMap_adjointHS (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    (adjointHS T).toContinuousLinearMap = T.toContinuousLinearMap.adjoint := rfl

/-- Applying `adjointHS` twice returns the original Hilbert–Schmidt operator. -/
@[simp]
theorem adjointHS_adjointHS (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    adjointHS (adjointHS T) = T := by
  ext x
  simp

/-- The inverse of `adjointHS` is `adjointHS` in the reverse direction. -/
@[simp]
theorem adjointHS_symm_apply (S : TauCeti.HilbertSchmidtOp ℝ Y X) :
    (adjointHS (X := X) (Y := Y)).symm S = adjointHS S := rfl

/-- The rank-one Hilbert–Schmidt operator `v ⊗ u : X → Y`, defined by `x ↦ ⟪u, x⟫_ℝ • v`. -/
def hsRankOne (v : Y) (u : X) : TauCeti.HilbertSchmidtOp ℝ X Y :=
  TauCeti.HilbertSchmidtOp.rankOne u v

/-- Definitional unfolding of `hsRankOne`. -/
theorem hsRankOne_def (v : Y) (u : X) :
    hsRankOne v u = TauCeti.HilbertSchmidtOp.rankOne u v := rfl

/-- Underlying continuous linear map of `hsRankOne v u`. -/
@[simp, grind =]
theorem toContinuousLinearMap_hsRankOne (v : Y) (u : X) :
    (hsRankOne v u).toContinuousLinearMap = InnerProductSpace.rankOne ℝ v u := rfl

/-- Pointwise evaluation `(v ⊗ u)(x) = ⟪u, x⟫_ℝ • v`. -/
@[simp, grind =]
theorem hsRankOne_apply (v : Y) (u x : X) :
    (hsRankOne v u).toContinuousLinearMap x = ⟪u, x⟫_ℝ • v := rfl

/-- Adjoint of a rank-one Hilbert–Schmidt operator: `(v ⊗ u)* = u ⊗ v`. -/
@[simp, grind =]
theorem adjointHS_hsRankOne (v : Y) (u : X) :
    adjointHS (hsRankOne v u) = hsRankOne u v := by
  ext y
  simp [InnerProductSpace.adjoint_rankOne]

/-- Pointwise action of the adjoint of a rank-one operator: `(v ⊗ u)* y = ⟪v, y⟫_ℝ • u`. -/
theorem toContinuousLinearMap_adjointHS_hsRankOne_apply (v : Y) (u : X) (y : Y) :
    (adjointHS (hsRankOne v u)).toContinuousLinearMap y = ⟪v, y⟫_ℝ • u := by
  simp

/-- Self outer product identity: `u ⊗ u = ‖u‖² • P_{ℝ u}` as bounded operators on `X`. -/
theorem toContinuousLinearMap_hsRankOne_self (u : X) :
    (hsRankOne u u).toContinuousLinearMap =
      (‖u‖ ^ 2) • (Submodule.span ℝ ({u} : Set X)).starProjection := by
  by_cases hu : u = 0
  · subst hu
    ext x
    simp
  · ext x
    have hproj : (Submodule.span ℝ ({u} : Set X)).starProjection x =
        (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
      have hmem : (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u ∈ Submodule.span ℝ ({u} : Set X) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      have horth : x - (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u ∈ (Submodule.span ℝ ({u} : Set X))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
        rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hne, sub_self]
      exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
    have hne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    simp only [hsRankOne_apply, smul_apply, hproj, smul_smul,
      mul_div_cancel₀ _ hne]

/-- Hilbert–Schmidt norm of a rank-one operator: `‖v ⊗ u‖_HS = ‖v‖ * ‖u‖`. -/
@[simp]
theorem norm_hsRankOne (v : Y) (u : X) : ‖hsRankOne v u‖ = ‖v‖ * ‖u‖ := by
  rw [hsRankOne_def, TauCeti.HilbertSchmidtOp.norm_rankOne, mul_comm]

@[simp] theorem hsRankOne_zero_left (u : X) : hsRankOne (0 : Y) u = 0 :=
  TauCeti.HilbertSchmidtOp.rankOne_zero_right u

@[simp] theorem hsRankOne_zero_right (v : Y) : hsRankOne v (0 : X) = 0 :=
  TauCeti.HilbertSchmidtOp.rankOne_zero_left v

theorem hsRankOne_add_left (v₁ v₂ : Y) (u : X) :
    hsRankOne (v₁ + v₂) u = hsRankOne v₁ u + hsRankOne v₂ u :=
  TauCeti.HilbertSchmidtOp.rankOne_add_right u v₁ v₂

theorem hsRankOne_add_right (v : Y) (u₁ u₂ : X) :
    hsRankOne v (u₁ + u₂) = hsRankOne v u₁ + hsRankOne v u₂ :=
  TauCeti.HilbertSchmidtOp.rankOne_add_left u₁ u₂ v

theorem hsRankOne_sub_left (v₁ v₂ : Y) (u : X) :
    hsRankOne (v₁ - v₂) u = hsRankOne v₁ u - hsRankOne v₂ u :=
  TauCeti.HilbertSchmidtOp.rankOne_sub_right u v₁ v₂

theorem hsRankOne_sub_right (v : Y) (u₁ u₂ : X) :
    hsRankOne v (u₁ - u₂) = hsRankOne v u₁ - hsRankOne v u₂ :=
  TauCeti.HilbertSchmidtOp.rankOne_sub_left u₁ u₂ v

@[simp] theorem hsRankOne_smul_left (c : ℝ) (v : Y) (u : X) :
    hsRankOne (c • v) u = c • hsRankOne v u :=
  TauCeti.HilbertSchmidtOp.rankOne_smul_right c u v

@[simp] theorem hsRankOne_smul_right (c : ℝ) (v : Y) (u : X) :
    hsRankOne v (c • u) = c • hsRankOne v u := by
  rw [hsRankOne_def, hsRankOne_def]
  simp

/-- Hilbert–Schmidt inner product with a rank-one operator on the right:
`⟪T, v ⊗ u⟫_HS = ⟪T u, v⟫_ℝ`. -/
theorem inner_hsRankOne_right (T : TauCeti.HilbertSchmidtOp ℝ X Y) (v : Y) (u : X) :
    ⟪T, hsRankOne v u⟫_ℝ = ⟪T.toContinuousLinearMap u, v⟫_ℝ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ X
  rw [TauCeti.HilbertSchmidtOp.inner_eq_tsum T (hsRankOne v u) b]
  have hterm (i : _) :
      ⟪T.toContinuousLinearMap (b i), (hsRankOne v u).toContinuousLinearMap (b i)⟫_ℝ =
        ⟪u, b i⟫_ℝ * ⟪b i, T.toContinuousLinearMap.adjoint v⟫_ℝ := by
    rw [hsRankOne_apply, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hterm]
  rw [b.tsum_inner_mul_inner, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Operator-norm domination by the Hilbert–Schmidt norm:
`‖T.toContinuousLinearMap‖ ≤ ‖T‖`. -/
theorem opNorm_le_norm_hilbertSchmidtOp (T : TauCeti.HilbertSchmidtOp ℝ X Y) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ X
  rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
  exact T.toContinuousLinearMap.norm_le_hilbertSchmidtNorm b
    (T.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)

/-- Post-composition of a rank-one operator: `L ∘ (v ⊗ u) = (L v) ⊗ u`. -/
@[simp]
theorem postComp_hsRankOne (L : Y →L[ℝ] Z) (v : Y) (u : X) :
    TauCeti.HilbertSchmidtOp.postComp L (hsRankOne v u) = hsRankOne (L v) u := by
  ext x
  simp

/-- Pre-composition of a rank-one operator: `(v ⊗ u) ∘ R = v ⊗ (R* u)`. -/
@[simp]
theorem preComp_hsRankOne (R : Z →L[ℝ] X) (v : Y) (u : X) :
    TauCeti.HilbertSchmidtOp.preComp R (hsRankOne v u) = hsRankOne v (R.adjoint u) := by
  ext z
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- Composition of two bounded operators when one is `T : HilbertSchmidtOp ℝ X X` and the other is
rank-one `v ⊗ u`: `(v ⊗ u) ∘ T = v ⊗ (T* u)`. -/
theorem postComp_hsRankOne_left (T : TauCeti.HilbertSchmidtOp ℝ X Y) (w : Z) (v : Y) :
    TauCeti.HilbertSchmidtOp.postComp (hsRankOne w v).toContinuousLinearMap T =
      hsRankOne w (T.toContinuousLinearMap.adjoint v) := by
  ext x
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- Pre-composition of `T : HilbertSchmidtOp ℝ X Y` with a rank-one operator `u ⊗ z`:
`T ∘ (u ⊗ z) = (T u) ⊗ z`. -/
theorem preComp_hsRankOne_right (T : TauCeti.HilbertSchmidtOp ℝ X Y) (u : X) (z : Z) :
    TauCeti.HilbertSchmidtOp.preComp (hsRankOne u z).toContinuousLinearMap T =
      hsRankOne (T.toContinuousLinearMap u) z := by
  ext w
  simp

end HilbertSchmidtAPI

/-! ### Auxiliary denominator function `\delta` -/

section AuxDelta

/-- Auxiliary function `δ(ξ) = ξ` if `ξ ≠ 0` and `δ(0) = 1`, used to unify the four cases of
`A†` and `P_C` into a single closed-form expression. -/
def auxDelta (ξ : ℝ) : ℝ :=
  if ξ = 0 then 1 else ξ

/-- Definitional unfolding of `auxDelta`. -/
theorem auxDelta_def (ξ : ℝ) : auxDelta ξ = if ξ = 0 then 1 else ξ := rfl

@[simp] theorem auxDelta_zero : auxDelta 0 = 1 := ite_eq_left rfl

@[simp] theorem auxDelta_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) : auxDelta ξ = ξ := ite_eq_right hξ

theorem auxDelta_ne_zero (ξ : ℝ) : auxDelta ξ ≠ 0 := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp [hξ]

end AuxDelta

end Papers.arxiv_2105_12222
