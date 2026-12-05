module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, "Representations and
   O-operators of Hom-(pre)-Jacobi-Jordan algebras", arXiv:2105.14650 (v1),
   https://arxiv.org/abs/2105.14650. Original paper copyright (c) 2021 Sylvain Attan, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14650.MatchedPairOOpHomJJ
public import Papers.arxiv_2105_14650.HomPreJacobiJordan

/-!
# $\mathcal{O}$-Operator Induced Left Hom-Pre-Jacobi–Jordan Algebras (`arXiv:2105.14650`)

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines 525–630):
left Hom-pre-Jacobi–Jordan algebra structures on `M` and `LinearMap.range T` induced by an
$\mathcal{O}$-operator `T : M →ₗ[R] A`, associated sub-adjacent Hom-Jacobi–Jordan structures,
weight-zero Hom-Rota–Baxter splitting, characterization of compatible left
Hom-pre-Jacobi–Jordan structures via bijective $\mathcal{O}$-operators, the induced
representation `oOperatorInducedAction` on `H.toHomModule`, and concrete non-vacuity witnesses on
`jjFourHomAlg` and `jjFourOOperator`.

## Main declarations

- Induced left Hom-pre-Jacobi–Jordan algebras on `M` and `LinearMap.range T` (`main.tex`, lines
  525–551, ``, ``, ``):
  `oOperatorPreMul`, `oOperatorPreMul_multiplicative`, `oOperatorPreHomAlg`,
  `IsHomJJOOperator.preHomAlg_isLeftHomPreJacobiJordan`, `oOperatorPrePlusToTargetHom`,
  `oOperatorRange_twist_mem`, `oOperatorRange_mul_mem`, `oOperatorRangeHomAlg`,
  `oOperatorRangeInclusion`, `oOperatorRangeHomAlg_isHomJacobiJordan`,
  `oOperatorRange_preMul_ker`, `oOperatorRangePreHomAlg`, `oOperatorPreToRangeHom`,
  `oOperatorPreToRangeHom_surjective`, `IsHomJJOOperator.rangePreHomAlg_isLeftHomPreJacobiJordan`,
  `oOperatorRangePreHomAlg_plus_eq`, `oOperatorRangePrePlusInclusion`.
- Rota–Baxter splitting (`main.tex`, lines 553–562):
  `rotaBaxterPreMul`, `rotaBaxterPreHomAlg`,
  `IsHomRotaBaxterOp.preHomAlg_isLeftHomPreJacobiJordan`.
- Invertible $\mathcal{O}$-operator classification (`main.tex`, lines 565–584):
  `oOperatorBijectivePreMul`, `oOperatorBijectivePreHomAlg`,
  `exists_compatible_leftHomPreJacobiJordan_iff_exists_bijective_oOperator`.
- Induced representation (`main.tex`, lines 587–630):
  `oOperatorInducedAction`, `IsHomJJOOperator.isHomJJRepr_induced`.
- Concrete witness: `jjFour_oOperatorInduced_witness`.

## Source correspondence & errata (`main.tex`, lines 525–630)

- Line 536 (``): writes $T(u) \bullet T(v) := T(u \ast v)$ using $\ast$ where the
  induced left Hom-pre-Jacobi–Jordan product $T(u \cdot v) = T(\rho(T(u)) v)$ from
  `` is intended, and omits verifying well-definedness on $T(V)$ when $T$ is
  non-injective; well-definedness follows from `T k = 0 → T (ρ (T u) k) = 0` via ``
  (`oOperatorRange_preMul_ker`, `oOperatorRangePreHomAlg`).
- Line 547: writes `ρ(tv)` for `ρ(T(v))` and `ρ(tu)` for `ρ(T(u))`.
- Line 571: writes `(A, ad, α)` where the left-multiplication representation `(P.toHomModule,
  P.mul)` of the left Hom-pre-Jacobi–Jordan algebra `P` on `P.plus` (lines 517–520) is meant.
-/

public section

universe u

namespace Papers.arxiv_2105_14650

/-! ### 1. Induced left Hom-pre-Jacobi–Jordan structures on `M` and `LinearMap.range T` -/

section InducedPreJJ

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Induced bilinear product `u · v := ρ (T u) v` on `M` from `ρ : A →ₗ[R] Module.End R M` and
`T : M →ₗ[R] A` (``). -/
def oOperatorPreMul (_H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A) :
    M →ₗ[R] M →ₗ[R] M where
  toFun u :=
    { toFun := fun v ↦ ρ (T u) v
      map_add' := fun v₁ v₂ ↦ map_add (ρ (T u)) v₁ v₂
      map_smul' := fun r v ↦ map_smul (ρ (T u)) r v }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp
  map_smul' r u := LinearMap.ext fun v ↦ by simp

/-- Definitional unfolding of `oOperatorPreMul`. -/
theorem oOperatorPreMul_def (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (u v : M) : oOperatorPreMul H ρ T u v = ρ (T u) v := by
  rfl

/-- Evaluation of `oOperatorPreMul`. -/
@[simp, grind =]
theorem oOperatorPreMul_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (u v : M) : oOperatorPreMul H ρ T u v = ρ (T u) v := by
  rfl

/-- Twist multiplicativity of `oOperatorPreMul` under `V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist`
and `T ∘ₗ V.twist = H.twist ∘ₗ T`. -/
theorem oOperatorPreMul_multiplicative (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) (u v : M) :
    V.twist (oOperatorPreMul H ρ T u v) = oOperatorPreMul H ρ T (V.twist u) (V.twist v) := by
  simp only [oOperatorPreMul_apply]
  have h1 := DFunLike.congr_fun (hcomp (T u)) v
  have h2 := DFunLike.congr_fun hTtw u
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2]

/-- Induced multiplicative Hom-algebra `(M, oOperatorPreMul H ρ T, V.twist)` (``,
`main.tex`, lines 527–530). -/
def oOperatorPreHomAlg (H : HomAlgebra R A) (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M)
    (T : M →ₗ[R] A) (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) : HomAlgebra R M where
  twist := V.twist
  mul := oOperatorPreMul H ρ T
  map_mul' := oOperatorPreMul_multiplicative H V ρ T hcomp hTtw

/-- Underlying Hom-module of `oOperatorPreHomAlg`. -/
@[simp, grind =]
theorem oOperatorPreHomAlg_toHomModule (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) :
    (oOperatorPreHomAlg H V ρ T hcomp hTtw).toHomModule = V := by
  rfl

/-- Evaluation of the twist map of `oOperatorPreHomAlg`. -/
@[grind =]
theorem oOperatorPreHomAlg_twist (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) :
    (oOperatorPreHomAlg H V ρ T hcomp hTtw).twist = V.twist := by
  rfl

/-- Evaluation of the multiplication of `oOperatorPreHomAlg`. -/
@[simp, grind =]
theorem oOperatorPreHomAlg_mul_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hTtw : T ∘ₗ V.twist = H.twist ∘ₗ T) (u v : M) :
    (oOperatorPreHomAlg H V ρ T hcomp hTtw).mul u v = ρ (T u) v := by
  rfl

/-- Proposition `` (part 1, `main.tex`, lines 525–530): if `(V, ρ)` is a
representation of `H` and `T` is an $\mathcal{O}$-operator associated to `(V, ρ)`, then
`oOperatorPreHomAlg H V ρ T hρ.1 hT.1` is a left Hom-pre-Jacobi–Jordan algebra. -/
theorem IsHomJJOOperator.preHomAlg_isLeftHomPreJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomJJOOperator H V ρ T) (hρ : IsHomJJRepr H V ρ) :
    IsLeftHomPreJacobiJordan (oOperatorPreHomAlg H V ρ T hρ.1 hT.1) := by
  refine (isLeftHomPreJacobiJordan_iff_antiCommutator _).mpr fun u v w ↦ ?_
  simp only [oOperatorPreHomAlg_mul_apply, oOperatorPreHomAlg_twist]
  have hTw (z : M) : T (V.twist z) = H.twist (T z) := DFunLike.congr_fun hT.1 z
  rw [← hT.2 u v, hρ.map_mul_comp_apply (T u) (T v) w, ← hTw u, ← hTw v]

/-- Associated sub-adjacent Hom-algebra `(oOperatorPreHomAlg H V ρ T hρ.1 hT.1).plus` is
Hom-Jacobi–Jordan (`main.tex`, lines 531–532). -/
theorem IsHomJJOOperator.preHomAlg_plus_isHomJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomJJOOperator H V ρ T) (hρ : IsHomJJRepr H V ρ) :
    IsHomJacobiJordan (oOperatorPreHomAlg H V ρ T hρ.1 hT.1).plus :=
  (hT.preHomAlg_isLeftHomPreJacobiJordan hρ).plus_isHomJacobiJordan

/-- Proposition `` (part 2, `main.tex`, lines 531–532): `T` is a Hom-algebra
morphism from `(oOperatorPreHomAlg H V ρ T hcomp hT.1).plus` to `H`. -/
def oOperatorPrePlusToTargetHom {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) :
    HomAlgebraHom (oOperatorPreHomAlg H V ρ T hcomp hT.1).plus H where
  toLinearMap := T
  map_twist' u := DFunLike.congr_fun hT.1 u
  map_mul' u v := by
    simp only [HomAlgebra.plus_mul_apply, oOperatorPreHomAlg_mul_apply]
    exact (hT.2 u v).symm

/-- Evaluation of `oOperatorPrePlusToTargetHom`. -/
@[simp, grind =]
theorem oOperatorPrePlusToTargetHom_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist) (u : M) :
    oOperatorPrePlusToTargetHom hT hcomp u = T u := by
  rfl

/-- `LinearMap.range T` is closed under `H.twist` when `T` is an $\mathcal{O}$-operator. -/
theorem oOperatorRange_twist_mem {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) {x : A}
    (hx : x ∈ LinearMap.range T) : H.twist x ∈ LinearMap.range T := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨V.twist u, DFunLike.congr_fun hT.1 u⟩

/-- `LinearMap.range T` is closed under `H.mul` when `T` is an $\mathcal{O}$-operator. -/
theorem oOperatorRange_mul_mem {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) {x y : A}
    (hx : x ∈ LinearMap.range T) (hy : y ∈ LinearMap.range T) :
    H.mul x y ∈ LinearMap.range T := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨ρ (T u) v + ρ (T v) u, (hT.2 u v).symm⟩

/-- Induced Hom-subalgebra of `H` on `LinearMap.range T` (`main.tex`, lines 532–533). -/
def oOperatorRangeHomAlg (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) :
    HomAlgebra R (LinearMap.range T) where
  twist := H.twist.restrict fun _ hx ↦ oOperatorRange_twist_mem hT hx
  mul := LinearMap.mk₂ R
    (fun x y ↦ ⟨H.mul x.1 y.1, oOperatorRange_mul_mem hT x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [SetLike.val_smul, map_smul]))
  map_mul' x y := Subtype.ext (H.map_mul x.1 y.1)

/-- Evaluation of the twist map on `oOperatorRangeHomAlg`. -/
@[simp, grind =]
theorem oOperatorRangeHomAlg_twist_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (x : LinearMap.range T) : ((oOperatorRangeHomAlg H V ρ hT).twist x : A) = H.twist x.1 := by
  rfl

/-- Evaluation of multiplication on `oOperatorRangeHomAlg`. -/
@[simp, grind =]
theorem oOperatorRangeHomAlg_mul_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (x y : LinearMap.range T) :
    ((oOperatorRangeHomAlg H V ρ hT).mul x y : A) = H.mul x.1 y.1 := by
  rfl

/-- Canonical Hom-algebra embedding of `oOperatorRangeHomAlg H V ρ hT` into `H`. -/
def oOperatorRangeInclusion (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) :
    HomAlgebraHom (oOperatorRangeHomAlg H V ρ hT) H where
  toLinearMap := (LinearMap.range T).subtype
  map_twist' _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `oOperatorRangeInclusion`. -/
@[simp, grind =]
theorem oOperatorRangeInclusion_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (x : LinearMap.range T) : oOperatorRangeInclusion H V ρ hT x = x.1 := by
  rfl

/-- Proposition `` (part 3, `main.tex`, lines 532–533): `oOperatorRangeHomAlg`
is a Hom-Jacobi–Jordan subalgebra of `H` when `H` is Hom-Jacobi–Jordan. -/
theorem oOperatorRangeHomAlg_isHomJacobiJordan {H : HomAlgebra R A} (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hH : IsHomJacobiJordan H)
    (hT : IsHomJJOOperator H V ρ T) :
    IsHomJacobiJordan (oOperatorRangeHomAlg H V ρ hT) :=
  hH.of_homAlgHom_injective (oOperatorRangeInclusion H V ρ hT) Subtype.val_injective

/-- Well-definedness helper for `oOperatorRangePreHomAlg`: if `T k = 0` then
`T (ρ (T u) k) = 0` by ``. -/
theorem oOperatorRange_preMul_ker {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) (u k : M)
    (hk : T k = 0) : T (ρ (T u) k) = 0 := by
  have h := hT.2 u k
  simp only [hk, map_zero, LinearMap.zero_apply, add_zero] at h
  exact h.symm

/-- Range-element form of `oOperatorRange_preMul_ker`: if `x ∈ LinearMap.range T` and `T k = 0`,
then `T (ρ x k) = 0`. -/
theorem oOperatorRange_preMul_ker_mem {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T) {x : A}
    (hx : x ∈ LinearMap.range T) {k : M} (hk : T k = 0) : T (ρ x k) = 0 := by
  obtain ⟨u, rfl⟩ := hx
  exact oOperatorRange_preMul_ker hT u k hk

/-- Induced multiplicative Hom-algebra on `LinearMap.range T` with product
`T u • T v = T (ρ (T u) v)` (`main.tex`, lines 533–537, ``). -/
noncomputable def oOperatorRangePreHomAlg (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) : HomAlgebra R (LinearMap.range T) where
  twist := H.twist.restrict fun _ hx ↦ oOperatorRange_twist_mem hT hx
  mul := LinearMap.mk₂ R
    (fun x y ↦ ⟨T (ρ x.1 (Classical.choose y.2)), LinearMap.mem_range_self T _⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun x y₁ y₂ ↦ Subtype.ext <| by
      have hk : T (Classical.choose (y₁ + y₂).2 -
          (Classical.choose y₁.2 + Classical.choose y₂.2)) = 0 := by
        simp [Classical.choose_spec y₁.2, Classical.choose_spec y₂.2,
          Classical.choose_spec (y₁ + y₂).2]
      have h0 := oOperatorRange_preMul_ker_mem hT x.2 hk
      rw [map_sub, map_sub, map_add, map_add, sub_eq_zero] at h0
      exact h0)
    (fun r x y ↦ Subtype.ext <| by
      have hk : T (Classical.choose (r • y).2 - r • Classical.choose y.2) = 0 := by
        simp [Classical.choose_spec y.2, Classical.choose_spec (r • y).2]
      have h0 := oOperatorRange_preMul_ker_mem hT x.2 hk
      rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at h0
      exact h0)
  map_mul' x y := Subtype.ext <| by
    have hTw (z : M) : T (V.twist z) = H.twist (T z) := DFunLike.congr_fun hT.1 z
    have h1 : H.twist (T (ρ x.1 (Classical.choose y.2))) =
        T (ρ (H.twist x.1) (V.twist (Classical.choose y.2))) := by
      rw [← hTw]
      have hc := DFunLike.congr_fun (hcomp x.1) (Classical.choose y.2)
      simp only [LinearMap.comp_apply] at hc
      rw [hc]
    have htw_y : H.twist y.1 ∈ LinearMap.range T := oOperatorRange_twist_mem hT y.2
    have hk : T (V.twist (Classical.choose y.2) - Classical.choose htw_y) = 0 := by
      rw [map_sub, hTw, Classical.choose_spec y.2, Classical.choose_spec htw_y, sub_self]
    have h0 := oOperatorRange_preMul_ker_mem hT (oOperatorRange_twist_mem hT x.2) hk
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h1.trans h0

/-- Evaluation of the twist map on `oOperatorRangePreHomAlg`. -/
@[simp, grind =]
theorem oOperatorRangePreHomAlg_twist_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (x : LinearMap.range T) :
    ((oOperatorRangePreHomAlg H V ρ hcomp hT).twist x : A) = H.twist x.1 := by
  rfl

/-- Evaluation of `oOperatorRangePreHomAlg` multiplication on elements `⟨T u, hu⟩` and
`⟨T v, hv⟩`. -/
@[simp, grind =]
theorem oOperatorRangePreHomAlg_mul_toRange (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (u v : M)
    {hu : T u ∈ LinearMap.range T} {hv : T v ∈ LinearMap.range T} :
    (oOperatorRangePreHomAlg H V ρ hcomp hT).mul ⟨T u, hu⟩ ⟨T v, hv⟩ =
      ⟨T (ρ (T u) v), LinearMap.mem_range_self T (ρ (T u) v)⟩ := by
  apply Subtype.ext
  have hk : T (Classical.choose hv - v) = 0 := by
    rw [map_sub, Classical.choose_spec hv, sub_self]
  have h0 := oOperatorRange_preMul_ker hT u (Classical.choose hv - v) hk
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0

/-- Evaluation of `oOperatorRangePreHomAlg` multiplication when `x.1 = T u` and `y.1 = T v`. -/
theorem oOperatorRangePreHomAlg_mul_eq {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    {hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist}
    {hT : IsHomJJOOperator H V ρ T} {x y : LinearMap.range T} {u v : M}
    (hx : x.1 = T u) (hy : y.1 = T v) :
    (oOperatorRangePreHomAlg H V ρ hcomp hT).mul x y =
      ⟨T (ρ (T u) v), LinearMap.mem_range_self T (ρ (T u) v)⟩ := by
  have hx' : x = ⟨T u, hx ▸ x.2⟩ := Subtype.ext hx
  have hy' : y = ⟨T v, hy ▸ y.2⟩ := Subtype.ext hy
  rw [hx', hy', oOperatorRangePreHomAlg_mul_toRange]

/-- Canonical Hom-algebra morphism `u ↦ ⟨T u, ...⟩` from `oOperatorPreHomAlg` to
`oOperatorRangePreHomAlg` (`main.tex`, line 539). -/
noncomputable def oOperatorPreToRangeHom {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) :
    HomAlgebraHom (oOperatorPreHomAlg H V ρ T hcomp hT.1)
      (oOperatorRangePreHomAlg H V ρ hcomp hT) where
  toLinearMap := T.rangeRestrict
  map_twist' u := Subtype.ext (DFunLike.congr_fun hT.1 u)
  map_mul' u v := (oOperatorRangePreHomAlg_mul_toRange H V ρ hcomp hT u v).symm

/-- Evaluation of `oOperatorPreToRangeHom`. -/
@[simp, grind =]
theorem oOperatorPreToRangeHom_apply {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (u : M) :
    oOperatorPreToRangeHom hcomp hT u = ⟨T u, LinearMap.mem_range_self T u⟩ := by
  rfl

/-- `oOperatorPreToRangeHom` is surjective onto `LinearMap.range T`. -/
theorem oOperatorPreToRangeHom_surjective {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) :
    Function.Surjective (oOperatorPreToRangeHom hcomp hT) := by
  rintro ⟨_, u, rfl⟩
  exact ⟨u, rfl⟩

/-- Any multiplicative Hom-algebra admitting a surjective Hom-algebra morphism from a left
Hom-pre-Jacobi–Jordan algebra is left Hom-pre-Jacobi–Jordan. -/
theorem IsLeftHomPreJacobiJordan.of_homAlgHom_surjective {B : Type*} [AddCommGroup B] [Module R B]
    {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B} (hH₁ : IsLeftHomPreJacobiJordan H₁)
    (f : HomAlgebraHom H₁ H₂) (hf : Function.Surjective f) :
    IsLeftHomPreJacobiJordan H₂ := by
  rw [isLeftHomPreJacobiJordan_iff]
  intro x y z
  obtain ⟨u, rfl⟩ := hf x
  obtain ⟨v, rfl⟩ := hf y
  obtain ⟨w, rfl⟩ := hf z
  have hmap (a b c : A) :
      antiHomAssociator H₂ (f a) (f b) (f c) = f (antiHomAssociator H₁ a b c) := by
    simp only [antiHomAssociator_apply, f.map_add, f.map_mul, f.map_twist]
  rw [hmap, hmap, hH₁.antiHomAssociator_swap u v w, f.map_neg]

/-- Proposition `` (part 4, `main.tex`, lines 533–537):
`oOperatorRangePreHomAlg H V ρ hρ.1 hT` is a left Hom-pre-Jacobi–Jordan algebra. -/
theorem IsHomJJOOperator.rangePreHomAlg_isLeftHomPreJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomJJOOperator H V ρ T) (hρ : IsHomJJRepr H V ρ) :
    IsLeftHomPreJacobiJordan (oOperatorRangePreHomAlg H V ρ hρ.1 hT) :=
  (hT.preHomAlg_isLeftHomPreJacobiJordan hρ).of_homAlgHom_surjective
    (oOperatorPreToRangeHom hρ.1 hT) (oOperatorPreToRangeHom_surjective hρ.1 hT)

/-- Proposition `` (part 5, `main.tex`, lines 538–539): the sub-adjacent
Hom-Jacobi–Jordan algebra `(oOperatorRangePreHomAlg H V ρ hcomp hT).plus` coincides with the
induced Hom-subalgebra `oOperatorRangeHomAlg H V ρ hT`. -/
theorem oOperatorRangePreHomAlg_plus_eq (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) :
    (oOperatorRangePreHomAlg H V ρ hcomp hT).plus = oOperatorRangeHomAlg H V ρ hT := by
  refine HomAlgebra.ext rfl (LinearMap.ext₂ fun x y ↦ Subtype.ext ?_)
  obtain ⟨u, hu⟩ := x.2
  obtain ⟨v, hv⟩ := y.2
  simp only [HomAlgebra.plus_mul_apply, Submodule.coe_add, oOperatorRangeHomAlg_mul_apply]
  rw [oOperatorRangePreHomAlg_mul_eq hu.symm hv.symm,
    oOperatorRangePreHomAlg_mul_eq hv.symm hu.symm, ← map_add T, ← hT.2 u v, hu, hv]

/-- Associated Hom-algebra `(oOperatorRangePreHomAlg H V ρ hρ.1 hT).plus` is Hom-Jacobi–Jordan. -/
theorem IsHomJJOOperator.rangePreHomAlg_plus_isHomJacobiJordan {H : HomAlgebra R A}
    {V : HomModule R M} {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A}
    (hT : IsHomJJOOperator H V ρ T) (hρ : IsHomJJRepr H V ρ) :
    IsHomJacobiJordan (oOperatorRangePreHomAlg H V ρ hρ.1 hT).plus :=
  (hT.rangePreHomAlg_isLeftHomPreJacobiJordan hρ).plus_isHomJacobiJordan

/-- Canonical Hom-algebra embedding of `(oOperatorRangePreHomAlg H V ρ hcomp hT).plus`
into `H`. -/
noncomputable def oOperatorRangePrePlusInclusion (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) :
    HomAlgebraHom (oOperatorRangePreHomAlg H V ρ hcomp hT).plus H where
  toLinearMap := (LinearMap.range T).subtype
  map_twist' _ := rfl
  map_mul' x y := by
    have heq := congrArg (fun S : HomAlgebra R (LinearMap.range T) ↦ (S.mul x y : A))
      (oOperatorRangePreHomAlg_plus_eq H V ρ hcomp hT)
    simpa using heq

/-- Evaluation of `oOperatorRangePrePlusInclusion`. -/
@[simp, grind =]
theorem oOperatorRangePrePlusInclusion_apply (H : HomAlgebra R A) (V : HomModule R M)
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (x : LinearMap.range T) :
    oOperatorRangePrePlusInclusion H V ρ hcomp hT x = x.1 := by
  rfl

end InducedPreJJ

/-! ### 2. Weight-zero Hom-Rota–Baxter splitting corollary -/

section RotaBaxterSplitting

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Induced bilinear product `x · y := H.mul (P x) y` from an endomorphism `P : A →ₗ[R] A`
(`main.tex`, lines 556–558). -/
def rotaBaxterPreMul (H : HomAlgebra R A) (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  oOperatorPreMul H H.mul P

/-- Definitional unfolding of `rotaBaxterPreMul`. -/
theorem rotaBaxterPreMul_def (H : HomAlgebra R A) (P : A →ₗ[R] A) (x y : A) :
    rotaBaxterPreMul H P x y = H.mul (P x) y := by
  rfl

/-- Evaluation of `rotaBaxterPreMul`. -/
@[simp, grind =]
theorem rotaBaxterPreMul_apply (H : HomAlgebra R A) (P : A →ₗ[R] A) (x y : A) :
    rotaBaxterPreMul H P x y = H.mul (P x) y := by
  rfl

/-- Induced multiplicative Hom-algebra `(A, rotaBaxterPreMul H P, H.twist)` on `A` (`main.tex`,
lines 553–558). -/
def rotaBaxterPreHomAlg (H : HomAlgebra R A) (P : A →ₗ[R] A)
    (hP : P ∘ₗ H.twist = H.twist ∘ₗ P) : HomAlgebra R A :=
  oOperatorPreHomAlg H H.toHomModule H.mul P (fun x ↦ LinearMap.ext fun y ↦ H.map_mul x y) hP

/-- Underlying Hom-module of `rotaBaxterPreHomAlg`. -/
@[simp, grind =]
theorem rotaBaxterPreHomAlg_toHomModule (H : HomAlgebra R A) (P : A →ₗ[R] A)
    (hP : P ∘ₗ H.twist = H.twist ∘ₗ P) :
    (rotaBaxterPreHomAlg H P hP).toHomModule = H.toHomModule := by
  rfl

/-- Evaluation of the twist map of `rotaBaxterPreHomAlg`. -/
@[grind =]
theorem rotaBaxterPreHomAlg_twist (H : HomAlgebra R A) (P : A →ₗ[R] A)
    (hP : P ∘ₗ H.twist = H.twist ∘ₗ P) :
    (rotaBaxterPreHomAlg H P hP).twist = H.twist := by
  rfl

/-- Evaluation of the multiplication of `rotaBaxterPreHomAlg`. -/
@[simp, grind =]
theorem rotaBaxterPreHomAlg_mul_apply (H : HomAlgebra R A) (P : A →ₗ[R] A)
    (hP : P ∘ₗ H.twist = H.twist ∘ₗ P) (x y : A) :
    (rotaBaxterPreHomAlg H P hP).mul x y = H.mul (P x) y := by
  rfl

/-- Corollary (`main.tex`, lines 553–562): a weight-zero Hom-Rota–Baxter operator `P` on a
Hom-Jacobi–Jordan algebra `H` induces a left Hom-pre-Jacobi–Jordan algebra
`rotaBaxterPreHomAlg H P hP.1`. -/
theorem IsHomRotaBaxterOp.preHomAlg_isLeftHomPreJacobiJordan {H : HomAlgebra R A}
    (hH : IsHomJacobiJordan H) {P : A →ₗ[R] A} (hP : IsHomRotaBaxterOp H (0 : R) P) :
    IsLeftHomPreJacobiJordan (rotaBaxterPreHomAlg H P hP.1) :=
  ((isHomRotaBaxterOp_zero_iff_isHomJJOOperator_regular hH P).mp
    hP).preHomAlg_isLeftHomPreJacobiJordan hH.isHomJJRepr_regular

end RotaBaxterSplitting

/-! ### 3. Invertible $\mathcal{O}$-operator classification corollary -/

section InvertibleOOperator

variable {R : Type*} {A : Type u} [CommRing R] [AddCommGroup A] [Module R A]

/-- Induced bilinear product `x · y := T (ρ x (e.symm y))` on `A` from a bijective
$\mathcal{O}$-operator `T` with linear equivalence `e = LinearEquiv.ofBijective T hbij`
(`main.tex`, line 578). -/
noncomputable def oOperatorBijectivePreMul {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hbij : Function.Bijective T) :
    A →ₗ[R] A →ₗ[R] A :=
  let e := LinearEquiv.ofBijective T hbij
  LinearMap.mk₂ R (fun x y ↦ T (ρ x (e.symm y)))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

/-- Definitional unfolding of `oOperatorBijectivePreMul`. -/
theorem oOperatorBijectivePreMul_def {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hbij : Function.Bijective T) (x y : A) :
    oOperatorBijectivePreMul ρ hbij x y =
      T (ρ x ((LinearEquiv.ofBijective T hbij).symm y)) := by
  rfl

/-- Evaluation of `oOperatorBijectivePreMul`. -/
@[simp, grind =]
theorem oOperatorBijectivePreMul_apply {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A} (hbij : Function.Bijective T) (x y : A) :
    oOperatorBijectivePreMul ρ hbij x y =
      T (ρ x ((LinearEquiv.ofBijective T hbij).symm y)) := by
  rfl

/-- Compatible multiplicative Hom-algebra `(A, x · y := T (ρ x (T⁻¹ y)), H.twist)` induced on `A`
by a bijective $\mathcal{O}$-operator `T` (`main.tex`, lines 573–583). -/
noncomputable def oOperatorBijectivePreHomAlg {M : Type*} [AddCommGroup M] [Module R M]
    (H : HomAlgebra R A) (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (hbij : Function.Bijective T) : HomAlgebra R A where
  twist := H.twist
  mul := oOperatorBijectivePreMul ρ hbij
  map_mul' x y := by
    let e := LinearEquiv.ofBijective T hbij
    have hTw (z : M) : T (V.twist z) = H.twist (T z) := DFunLike.congr_fun hT.1 z
    have hinv_tw : e.symm (H.twist y) = V.twist (e.symm y) := by
      apply e.injective
      change e (e.symm (H.twist y)) = T (V.twist (e.symm y))
      rw [hTw]
      change e (e.symm (H.twist y)) = H.twist (e (e.symm y))
      rw [e.apply_symm_apply, e.apply_symm_apply]
    have hc := DFunLike.congr_fun (hcomp x) (e.symm y)
    simp only [LinearMap.comp_apply] at hc
    simp only [oOperatorBijectivePreMul_apply]
    rw [← hTw, hc, hinv_tw]

/-- Underlying Hom-module of `oOperatorBijectivePreHomAlg`. -/
@[simp, grind =]
theorem oOperatorBijectivePreHomAlg_toHomModule {M : Type*} [AddCommGroup M] [Module R M]
    (H : HomAlgebra R A) (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (hbij : Function.Bijective T) :
    (oOperatorBijectivePreHomAlg H V ρ hcomp hT hbij).toHomModule = H.toHomModule := by
  rfl

/-- Evaluation of the twist map of `oOperatorBijectivePreHomAlg`. -/
@[grind =]
theorem oOperatorBijectivePreHomAlg_twist {M : Type*} [AddCommGroup M] [Module R M]
    (H : HomAlgebra R A) (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (hbij : Function.Bijective T) :
    (oOperatorBijectivePreHomAlg H V ρ hcomp hT hbij).twist = H.twist := by
  rfl

/-- Evaluation of the multiplication of `oOperatorBijectivePreHomAlg`. -/
@[simp, grind =]
theorem oOperatorBijectivePreHomAlg_mul_apply {M : Type*} [AddCommGroup M] [Module R M]
    (H : HomAlgebra R A) (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (hbij : Function.Bijective T) (x y : A) :
    (oOperatorBijectivePreHomAlg H V ρ hcomp hT hbij).mul x y =
      T (ρ x ((LinearEquiv.ofBijective T hbij).symm y)) := by
  rfl

/-- Compatibility `(oOperatorBijectivePreHomAlg H V ρ hcomp hT hbij).plus = H` (`main.tex`, lines
579–583). -/
theorem oOperatorBijectivePreHomAlg_plus_eq {M : Type*} [AddCommGroup M] [Module R M]
    (H : HomAlgebra R A) (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) {T : M →ₗ[R] A}
    (hcomp : ∀ x : A, V.twist ∘ₗ ρ x = ρ (H.twist x) ∘ₗ V.twist)
    (hT : IsHomJJOOperator H V ρ T) (hbij : Function.Bijective T) :
    (oOperatorBijectivePreHomAlg H V ρ hcomp hT hbij).plus = H := by
  refine HomAlgebra.ext rfl (LinearMap.ext₂ fun x y ↦ ?_)
  let e := LinearEquiv.ofBijective T hbij
  have hx : T (e.symm x) = x := e.apply_symm_apply x
  have hy : T (e.symm y) = y := e.apply_symm_apply y
  simp only [HomAlgebra.plus_mul_apply, oOperatorBijectivePreHomAlg_mul_apply, ← map_add]
  nth_rw 1 [← hx]
  nth_rw 2 [← hy]
  rw [← hT.2 (e.symm x) (e.symm y), hx, hy]

/-- `oOperatorBijectivePreHomAlg H V ρ hρ.1 hT hbij` is a left Hom-pre-Jacobi–Jordan algebra. -/
theorem IsHomJJOOperator.bijectivePreHomAlg_isLeftHomPreJacobiJordan {M : Type*}
    [AddCommGroup M] [Module R M] {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (hρ : IsHomJJRepr H V ρ) (hbij : Function.Bijective T) :
    IsLeftHomPreJacobiJordan (oOperatorBijectivePreHomAlg H V ρ hρ.1 hT hbij) := by
  let e := LinearEquiv.ofBijective T hbij
  let f : HomAlgebraHom (oOperatorPreHomAlg H V ρ T hρ.1 hT.1)
      (oOperatorBijectivePreHomAlg H V ρ hρ.1 hT hbij) :=
    { toLinearMap := T
      map_twist' := fun u ↦ DFunLike.congr_fun hT.1 u
      map_mul' := fun u v ↦ by
        simp only [oOperatorPreHomAlg_mul_apply, oOperatorBijectivePreHomAlg_mul_apply]
        change T (ρ (T u) v) = T (ρ (T u) (e.symm (T v)))
        rw [show e.symm (T v) = v from e.symm_apply_apply v] }
  exact (hT.preHomAlg_isLeftHomPreJacobiJordan hρ).of_homAlgHom_surjective f hbij.2

/-- Corollary (`main.tex`, lines 565–584): `H : HomAlgebra R A` admits a compatible left
Hom-pre-Jacobi–Jordan algebra structure `P` (`P.plus = H`) if and only if `H` admits an
invertible (bijective) $\mathcal{O}$-operator associated to some representation `(V, ρ)`. -/
theorem exists_compatible_leftHomPreJacobiJordan_iff_exists_bijective_oOperator
    (H : HomAlgebra R A) :
    (∃ P : HomAlgebra R A, P.plus = H ∧ IsLeftHomPreJacobiJordan P) ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
        (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A),
        IsHomJJRepr H V ρ ∧ IsHomJJOOperator H V ρ T ∧ Function.Bijective T := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl, hP⟩
    have hrep := (isLeftHomPreJacobiJordan_iff_plus_and_mul_isHomJJRepr P).mp hP
    refine ⟨A, inferInstance, inferInstance, P.toHomModule, P.mul, LinearMap.id, hrep.2,
      isHomJJOOperator_iff.mpr ⟨LinearMap.ext fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
      Function.bijective_id⟩
  · rintro ⟨M, _, _, V, ρ, T, hρ, hT, hbij⟩
    exact ⟨oOperatorBijectivePreHomAlg H V ρ hρ.1 hT hbij,
      oOperatorBijectivePreHomAlg_plus_eq H V ρ hρ.1 hT hbij,
      hT.bijectivePreHomAlg_isLeftHomPreJacobiJordan hρ hbij⟩

/-- Statement form of the Corollary (`main.tex`, lines 566–567) for a Hom-Jacobi–Jordan
algebra `H`. -/
theorem IsHomJacobiJordan.exists_compatible_leftHomPreJacobiJordan_iff {H : HomAlgebra R A}
    (_hH : IsHomJacobiJordan H) :
    (∃ P : HomAlgebra R A, P.plus = H ∧ IsLeftHomPreJacobiJordan P) ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M)
        (V : HomModule R M) (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A),
        IsHomJJRepr H V ρ ∧ IsHomJJOOperator H V ρ T ∧ Function.Bijective T :=
  exists_compatible_leftHomPreJacobiJordan_iff_exists_bijective_oOperator H

end InvertibleOOperator

/-! ### 4. Induced representation $\rho_T$ on `H.toHomModule` -/

section InducedRepresentation

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Induced linear action `ρ_T(u)(x) := H.mul (T u) x - T (ρ x u)` of `M` on `A` (`main.tex`,
lines 589–592). -/
def oOperatorInducedAction (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M) (T : M →ₗ[R] A) :
    M →ₗ[R] Module.End R A where
  toFun u :=
    { toFun := fun x ↦ H.mul (T u) x - T (ρ x u)
      map_add' := fun x₁ x₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun r x ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub]; rfl }
  map_add' u₁ u₂ := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]; abel
  map_smul' r u := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_sub,
      RingHom.id_apply]

/-- Definitional unfolding of `oOperatorInducedAction`. -/
theorem oOperatorInducedAction_def (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (T : M →ₗ[R] A) (u : M) (x : A) :
    oOperatorInducedAction H ρ T u x = H.mul (T u) x - T (ρ x u) := by
  rfl

/-- Evaluation of `oOperatorInducedAction`. -/
@[simp, grind =]
theorem oOperatorInducedAction_apply (H : HomAlgebra R A) (ρ : A →ₗ[R] Module.End R M)
    (T : M →ₗ[R] A) (u : M) (x : A) :
    oOperatorInducedAction H ρ T u x = H.mul (T u) x - T (ρ x u) := by
  rfl

/-- Proposition (`main.tex`, lines 587–630): if `H` is Hom-Jacobi–Jordan, `(V, ρ)` is a
representation of `H`, and `T` is an $\mathcal{O}$-operator associated to `(V, ρ)`, then
`(H.toHomModule, oOperatorInducedAction H ρ T)` is a representation of the sub-adjacent
Hom-Jacobi–Jordan algebra `(oOperatorPreHomAlg H V ρ T hρ.1 hT.1).plus`. -/
theorem IsHomJJOOperator.isHomJJRepr_induced {H : HomAlgebra R A} {V : HomModule R M}
    {ρ : A →ₗ[R] Module.End R M} {T : M →ₗ[R] A} (hT : IsHomJJOOperator H V ρ T)
    (hH : IsHomJacobiJordan H) (hρ : IsHomJJRepr H V ρ) :
    IsHomJJRepr (oOperatorPreHomAlg H V ρ T hρ.1 hT.1).plus H.toHomModule
      (oOperatorInducedAction H ρ T) := by
  have hTw (z : M) : T (V.twist z) = H.twist (T z) := DFunLike.congr_fun hT.1 z
  refine isHomJJRepr_iff_pointwise.mpr ⟨fun u x ↦ ?_, fun u v x ↦ ?_⟩
  · simp only [HomAlgebra.plus_twist, oOperatorPreHomAlg_twist, oOperatorInducedAction_apply,
      map_sub, H.map_mul]
    rw [← hTw u, ← hTw (ρ x u), hρ.comp_twist_apply x u]
  · have hcomp_eq (u' v' : M) :
        oOperatorInducedAction H ρ T (V.twist u') (oOperatorInducedAction H ρ T v' x) =
          H.mul (H.twist (T u')) (H.mul (T v') x) - T (ρ (T (V.twist u')) (ρ x v')) +
            T (ρ (T (V.twist v')) (ρ x u')) + T (ρ (H.twist x) (ρ (T v') u')) := by
      simp only [oOperatorInducedAction_apply, map_sub, hTw u']
      rw [← hTw u', hT.2 (V.twist u') (ρ x v'), hρ.map_mul_comp_apply (T v') x u', hTw v']
      simp only [map_add, map_neg, map_sub]
      abel
    have hJ := hH.homJacobian_eq_zero (T u) (T v) x
    rw [homJacobian_apply, hH.mul_comm (H.mul (T v) x) (H.twist (T u)), hH.mul_comm x (T u),
      hH.mul_comm (H.mul (T u) x) (H.twist (T v))] at hJ
    have hJ' : H.mul (H.mul (T u) (T v)) (H.twist x) =
        -(H.mul (H.twist (T u)) (H.mul (T v) x)) - H.mul (H.twist (T v)) (H.mul (T u) x) := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hJ]
      abel
    simp only [HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist, oOperatorPreHomAlg_mul_apply,
      oOperatorPreHomAlg_twist]
    rw [hcomp_eq u v, hcomp_eq v u]
    simp only [oOperatorInducedAction_apply, ← hT.2 u v, map_add (ρ (H.twist x)), map_add T, hJ']
    abel

end InducedRepresentation

/-! ### 5. Concrete non-vacuity witnesses on `jjFourHomAlg` and `jjFourOOperator` -/

section Witness

/-- Concrete non-vacuity witness exercising `oOperatorPreHomAlg`, `oOperatorRangePreHomAlg`,
`oOperatorPreToRangeHom`, `rotaBaxterPreHomAlg`, bijectivity of `jjFourOOperator`, and
`oOperatorInducedAction` on `jjFourHomAlg`. -/
theorem jjFour_oOperatorInduced_witness :
    let H := jjFourHomAlg; let T := jjFourOOperator
    let hH := jjFour_homJJ_witness.2.2.2.2.1; let hreg := hH.isHomJJRepr_regular
    let hT := jjFour_isHomJJOOperator; let hRB := jjFour_isHomRotaBaxterOp
    let P := oOperatorPreHomAlg H H.toHomModule H.mul T hreg.1 hT.1
    let R_pre := oOperatorRangePreHomAlg H H.toHomModule H.mul hreg.1 hT
    let R_rb := rotaBaxterPreHomAlg H T hRB.1
    let ρ_T := oOperatorInducedAction H H.mul T
    let e₀ : JJFourAlg := JJFourAlg.ofProd (1, 0, 0, 0)
    IsLeftHomPreJacobiJordan P ∧ IsHomJacobiJordan P.plus ∧ P.mul e₀ e₀ ≠ 0 ∧
      Function.Surjective (oOperatorPreToRangeHom hreg.1 hT) ∧
      IsLeftHomPreJacobiJordan R_pre ∧
      R_pre.plus = oOperatorRangeHomAlg H H.toHomModule H.mul hT ∧
      (∃ u v : LinearMap.range T, R_pre.mul u v ≠ 0) ∧
      IsLeftHomPreJacobiJordan R_rb ∧ R_rb.mul e₀ e₀ ≠ 0 ∧
      Function.Bijective T ∧ IsHomJJRepr P.plus H.toHomModule ρ_T ∧ ρ_T e₀ e₀ ≠ 0 := by
  have hH := jjFour_homJJ_witness.2.2.2.2.1
  have hreg := hH.isHomJJRepr_regular
  have hT := jjFour_isHomJJOOperator
  have hRB := jjFour_isHomRotaBaxterOp
  let P := oOperatorPreHomAlg jjFourHomAlg jjFourHomAlg.toHomModule jjFourHomAlg.mul
    jjFourOOperator hreg.1 hT.1
  let R_pre := oOperatorRangePreHomAlg jjFourHomAlg jjFourHomAlg.toHomModule jjFourHomAlg.mul
    hreg.1 hT
  let R_rb := rotaBaxterPreHomAlg jjFourHomAlg jjFourOOperator hRB.1
  let ρ_T := oOperatorInducedAction jjFourHomAlg jjFourHomAlg.mul jjFourOOperator
  let e₀ : JJFourAlg := JJFourAlg.ofProd (1, 0, 0, 0)
  have hTbij : Function.Bijective jjFourOOperator := by
    let inv : JJFourAlg →ₗ[ℚ] JJFourAlg :=
      { toFun := fun x ↦ let c := JJFourAlg.ofProd.symm x
          JJFourAlg.ofProd (c.1, 2 * c.2.1, c.2.2.1, 2 * c.2.2.2)
        map_add' := fun _ _ ↦ JJFourAlg.ofProd.symm.injective <| by ext <;> simp <;> ring
        map_smul' := fun _ _ ↦ JJFourAlg.ofProd.symm.injective <| by ext <;> simp <;> ring }
    refine ⟨fun x y hxy ↦ JJFourAlg.ofProd.symm.injective <| ?_,
      fun y ↦ ⟨inv y, JJFourAlg.ofProd.symm.injective <| ?_⟩⟩
    · have h := congrArg JJFourAlg.ofProd.symm hxy
      simp only [jjFourOOperator_apply, Prod.mk.injEq] at h
      ext <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · ext <;> simp [inv]
  refine ⟨hT.preHomAlg_isLeftHomPreJacobiJordan hreg,
    hT.preHomAlg_plus_isHomJacobiJordan hreg, fun h0 ↦ ?_,
    oOperatorPreToRangeHom_surjective hreg.1 hT,
    hT.rangePreHomAlg_isLeftHomPreJacobiJordan hreg,
    oOperatorRangePreHomAlg_plus_eq jjFourHomAlg jjFourHomAlg.toHomModule
      jjFourHomAlg.mul hreg.1 hT,
    ⟨⟨jjFourOOperator e₀, LinearMap.mem_range_self _ e₀⟩,
      ⟨jjFourOOperator e₀, LinearMap.mem_range_self _ e₀⟩, fun h0 ↦ ?_⟩,
    hRB.preHomAlg_isLeftHomPreJacobiJordan hH, fun h0 ↦ ?_, hTbij,
    hT.isHomJJRepr_induced hH hreg, fun h0 ↦ ?_⟩
  · simpa [P, e₀] using congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).2.1) h0
  · have h := congrArg (fun u : LinearMap.range jjFourOOperator ↦
      (JJFourAlg.ofProd.symm u.1).2.1) h0
    simp only [oOperatorRangePreHomAlg_mul_toRange] at h
    simp [e₀] at h
  · simpa [R_rb, e₀] using congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).2.1) h0
  · have h := congrArg (fun w ↦ (JJFourAlg.ofProd.symm w).2.1) h0
    simp at h
    norm_num at h

end Witness

end Papers.arxiv_2105_14650
