module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Twisted
   Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras", arXiv:2107.13950,
   https://arxiv.org/abs/2107.13950, DOI: https://doi.org/10.1142/S0219887821502236. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.ThreeLie.AbelianExtension

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Twisted Rota-Baxter Operators on 3-Lie Algebras (§2.1 & §2.3 Morphisms)

This module formalizes Section 2.1 (`main.tex` L381–567) together with homomorphisms and
isomorphisms of `Φ`-twisted Rota-Baxter operators from Section 2.3 (`main.tex` L734–744) of
Shuai Hou and Yunhe Sheng, *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras*
(`arXiv:2107.13950`):

1. **`Φ`-twisted Rota-Baxter operators** (`IsTwistedRotaBaxterOp`, Definition L459–464) and their
   specializations to relative Rota-Baxter / `𝒪`-operators (`IsRelativeRotaBaxterOp`) and
   weight-zero Rota-Baxter operators (`IsWeightZeroRotaBaxterOp`, Remark L466–469).
2. **Construction from invertible linear maps** (`isCocycle2_neg_dZeroAlt3`,
   `isTwistedRotaBaxterOp_symm_neg_dZeroAlt3`, Proposition L471–481): if `f : L ≃ₗ[R] V`, then
   `T = f⁻¹ : V →ₗ[R] L` is a `(-d f)`-twisted Rota-Baxter operator.
3. **Graph characterization in `L ⋉_Φ V`** (`graphSubmodule`,
   `isTwistedRotaBaxterOp_iff_graph_bracket_mem`,
   `isTwistedRotaBaxterOp_iff_exists_graphSubalgebra`, `graphSubalgebra`,
   Theorem ``, L484–501) and the **induced 3-Lie algebra** `(V, [·, ·, ·]_T)`
   (`inducedBracket`, `InducedThreeLie`, `InducedThreeLie.toHom`,
   `InducedThreeLie.equivGraphSubalgebra`, Corollary ``, L504–511).
4. **Shear isomorphism `Ψ_f` and `T`-admissible 1-cocycles** (`psiShearEquiv`,
   Proposition `` L515–533; `IsAdmissibleCocycle1`, Definition L535–538;
   `twistedOpOfAdmissible`, `map_psiShearAuto_graphSubmodule`, and
   `isTwistedRotaBaxterOp_twistedOpOfAdmissible`, Proposition L540–548;
   `inducedThreeLieEquivOfAdmissible`, Proposition L551–567).
5. **Homomorphisms and isomorphisms of `Φ`-twisted Rota-Baxter operators** (`IsTwistedRBHom`,
   `TwistedRBHom`, `TwistedRBIso`, Definition `` L734–744) and the induced
   3-Lie algebra homomorphism on `(V, [·, ·, ·]_T)`.

## Main declarations

- `Papers.arxiv_2107_13950.IsTwistedRotaBaxterOp`,
  `Papers.arxiv_2107_13950.IsRelativeRotaBaxterOp`,
  `Papers.arxiv_2107_13950.IsWeightZeroRotaBaxterOp`
- `Papers.arxiv_2107_13950.isTwistedRotaBaxterOp_symm_neg_dZeroAlt3`
- `Papers.arxiv_2107_13950.graphSubmodule`,
  `Papers.arxiv_2107_13950.isTwistedRotaBaxterOp_iff_exists_graphSubalgebra`,
  `Papers.arxiv_2107_13950.graphSubalgebra`
- `Papers.arxiv_2107_13950.inducedBracket`, `Papers.arxiv_2107_13950.InducedThreeLie`,
  `Papers.arxiv_2107_13950.InducedThreeLie.toHom`
- `Papers.arxiv_2107_13950.psiShearEquiv`, `Papers.arxiv_2107_13950.IsAdmissibleCocycle1`,
  `Papers.arxiv_2107_13950.twistedOpOfAdmissible`,
  `Papers.arxiv_2107_13950.isTwistedRotaBaxterOp_twistedOpOfAdmissible`,
  `Papers.arxiv_2107_13950.inducedThreeLieEquivOfAdmissible`
- `Papers.arxiv_2107_13950.IsTwistedRBHom`, `Papers.arxiv_2107_13950.TwistedRBHom`,
  `Papers.arxiv_2107_13950.TwistedRBIso`

## Source correspondence

- `main.tex` (§2.1 L381–567 and §2.3 L734–744):
  - Background L384–456 (``, ``, ``,
    ``) — `ThreeLie.Ring`, `ThreeLie.Algebra`,
    `ThreeLie.Derivation`, `ThreeLie.Rep`, `ThreeLie.Rep.adjoint`, `ThreeLie.Cochain`,
    `ThreeLie.Cohomology`, `ThreeLie.IsCocycle2`, `ThreeLie.TwistedSemidirect`
  - Definition L459 (``) — `IsTwistedRotaBaxterOp`
  - Remark L466 — `IsRelativeRotaBaxterOp`, `IsWeightZeroRotaBaxterOp`,
    `isTwistedRotaBaxterOp_zero_cocycle_iff`, `isTwistedRotaBaxterOp_adjoint_zero_iff`
  - Proposition L471 — `isCocycle2_neg_dZeroAlt3`, `isTwistedRotaBaxterOp_symm_neg_dZeroAlt3`,
    `isTwistedRotaBaxterOp_ofBijective_symm_neg_dZeroAlt3`
  - Theorem L484 (``) — `graphSubmodule`,
    `isTwistedRotaBaxterOp_iff_graph_bracket_mem`,
    `isTwistedRotaBaxterOp_iff_exists_graphSubalgebra`, `graphSubalgebra`
  - Corollary L504 (``, ``) — `inducedBracket`,
    `InducedThreeLie`, `InducedThreeLie.toHom`, `InducedThreeLie.equivGraphSubalgebra`
  - Proposition L519 (``) — `psiShearEquiv`
  - Definition L535 — `IsAdmissibleCocycle1`, `isAdmissibleCocycle1_iff_dZeroAlt3`
  - Proposition L540 — `twistedOpOfAdmissible`, `map_psiShearAuto_graphSubmodule`,
    `isTwistedRotaBaxterOp_twistedOpOfAdmissible`
  - Proposition L551 — `admissibleEquiv_inducedBracket`, `inducedThreeLieEquivOfAdmissible`
  - Definition L734 (``, ``, ``) —
    `IsTwistedRBHom`, `TwistedRBHom`, `TwistedRBIso`, `TwistedRBHom.toInducedHom`
-/

public section

universe u v w

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

private lemma update_cons3_zero {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by ext i; fin_cases i <;> rfl

/-! ### Definition L459, Remark L466, and Proposition L471 -/

/-- A linear map `T : V →ₗ[R] L` is a `Φ`-twisted Rota-Baxter operator on a 3-Lie `R`-algebra `L`
with respect to a representation `ρ : ThreeLie.Rep R L V` and an alternating trilinear map
`Φ : L [⋀^Fin 3]→ₗ[R] V` if
`⦃T u, T v, T w⦄ = T (ρ(T u, T v)w + ρ(T v, T w)u + ρ(T w, T u)v + Φ(T u, T v, T w))` for all
`u, v, w ∈ V` (`main.tex`, Definition L459–464, ``). -/
def IsTwistedRotaBaxterOp (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    ⦃T u, T v, T w⦄ =
      T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v + Φ ![T u, T v, T w])

/-- Relative Rota-Baxter operator (`𝒪`-operator) on a 3-Lie algebra `L` with respect to `(V; ρ)`
(`main.tex`, Remark L466–469). -/
def IsRelativeRotaBaxterOp (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (T : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    ⦃T u, T v, T w⦄ =
      T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v)

/-- Rota-Baxter operator of weight `0` on a 3-Lie algebra `L` (`main.tex`, Remark L466–469). -/
def IsWeightZeroRotaBaxterOp (R : Type u) (L : Type v)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] (P : L →ₗ[R] L) : Prop :=
  ∀ x y z : L,
    ⦃P x, P y, P z⦄ = P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄)

section BasicOperators

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `IsTwistedRotaBaxterOp`. -/
theorem isTwistedRotaBaxterOp_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) :
    IsTwistedRotaBaxterOp R L V ρ Φ T =
      ∀ u v w : V,
        ⦃T u, T v, T w⦄ =
          T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u +
            ρ.act (T w) (T u) v + Φ ![T u, T v, T w]) := by rfl

/-- Pointwise characterization of `IsTwistedRotaBaxterOp`. -/
@[simp, grind =] theorem isTwistedRotaBaxterOp_iff (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) :
    IsTwistedRotaBaxterOp R L V ρ Φ T ↔
      ∀ u v w : V,
        ⦃T u, T v, T w⦄ =
          T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u +
            ρ.act (T w) (T u) v + Φ ![T u, T v, T w]) := by rfl

/-- Applying the `Φ`-twisted Rota-Baxter identity to `(u, v, w)`. -/
theorem IsTwistedRotaBaxterOp.map_bracket {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) (u v w : V) :
    ⦃T u, T v, T w⦄ =
      T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u +
        ρ.act (T w) (T u) v + Φ ![T u, T v, T w]) :=
  hT u v w

variable (R L V) in
/-- The zero linear map `0 : V →ₗ[R] L` is a `Φ`-twisted Rota-Baxter operator for any `ρ` and `Φ`.
-/
theorem isTwistedRotaBaxterOp_zero (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) :
    IsTwistedRotaBaxterOp R L V ρ Φ 0 := by
  intro u v w
  have hΦ0 : Φ ![0, 0, 0] = 0 :=
    Φ.map_eq_zero_of_eq ![0, 0, 0] (i := 0) (j := 1) rfl (by decide)
  simp [hΦ0]

/-- Definitional unfolding of `IsRelativeRotaBaxterOp`. -/
theorem isRelativeRotaBaxterOp_def (ρ : ThreeLie.Rep R L V) (T : V →ₗ[R] L) :
    IsRelativeRotaBaxterOp R L V ρ T =
      ∀ u v w : V,
        ⦃T u, T v, T w⦄ =
          T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v) := by rfl

/-- Pointwise characterization of `IsRelativeRotaBaxterOp`. -/
@[simp, grind =] theorem isRelativeRotaBaxterOp_iff (ρ : ThreeLie.Rep R L V) (T : V →ₗ[R] L) :
    IsRelativeRotaBaxterOp R L V ρ T ↔
      ∀ u v w : V,
        ⦃T u, T v, T w⦄ =
          T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v) := by rfl

/-- Remark L466–469: when `Φ = 0`, `Φ`-twisted Rota-Baxter operators coincide with relative
Rota-Baxter operators (`𝒪`-operators). -/
theorem isTwistedRotaBaxterOp_zero_cocycle_iff (ρ : ThreeLie.Rep R L V) (T : V →ₗ[R] L) :
    IsTwistedRotaBaxterOp R L V ρ 0 T ↔ IsRelativeRotaBaxterOp R L V ρ T := by
  have hz (u v w : V) : (0 : L [⋀^Fin 3]→ₗ[R] V) ![T u, T v, T w] = 0 := rfl
  simp [isTwistedRotaBaxterOp_iff, isRelativeRotaBaxterOp_iff, hz]

/-- Definitional unfolding of `IsWeightZeroRotaBaxterOp`. -/
theorem isWeightZeroRotaBaxterOp_def (P : L →ₗ[R] L) :
    IsWeightZeroRotaBaxterOp R L P =
      ∀ x y z : L, ⦃P x, P y, P z⦄ = P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄) := by rfl

/-- Pointwise characterization of `IsWeightZeroRotaBaxterOp`. -/
@[simp, grind =] theorem isWeightZeroRotaBaxterOp_iff (P : L →ₗ[R] L) :
    IsWeightZeroRotaBaxterOp R L P ↔
      ∀ x y z : L, ⦃P x, P y, P z⦄ = P (⦃P x, P y, z⦄ + ⦃x, P y, P z⦄ + ⦃P x, y, P z⦄) := by rfl

/-- Remark L466–469: for the adjoint representation `ThreeLie.Rep.adjoint R L` and `Φ = 0`,
`Φ`-twisted Rota-Baxter operators coincide with Rota-Baxter operators of weight `0`. -/
theorem isTwistedRotaBaxterOp_adjoint_zero_iff (P : L →ₗ[R] L) :
    IsTwistedRotaBaxterOp R L L (ThreeLie.Rep.adjoint R L) 0 P ↔
      IsWeightZeroRotaBaxterOp R L P := by
  rw [isTwistedRotaBaxterOp_zero_cocycle_iff, isRelativeRotaBaxterOp_iff,
    isWeightZeroRotaBaxterOp_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [ThreeLie.Rep.adjoint_act_apply]
  rw [ThreeLie.Ring.bracket_cycle (P y) (P z) x, ThreeLie.Ring.bracket_cycle (P z) x (P y),
    ThreeLie.Ring.bracket_cycle (P z) (P x) y]

/-- For any linear map `f : L →ₗ[R] V`, `-d f` is an alternating 2-cocycle (`main.tex` L472). -/
theorem isCocycle2_neg_dZeroAlt3 (ρ : ThreeLie.Rep R L V) (f : L →ₗ[R] V) :
    ThreeLie.IsCocycle2 R L V ρ (-ThreeLie.Cochain.dZeroAlt3 R L V ρ f) :=
  (ThreeLie.isCocycle2_d_zero ρ f).neg

/-- Proposition L471–481: if `f : L ≃ₗ[R] V` is an invertible linear map, then
`T = f⁻¹ : V →ₗ[R] L` is a `Φ`-twisted Rota-Baxter operator with `Φ = -d f`. -/
theorem isTwistedRotaBaxterOp_symm_neg_dZeroAlt3 (ρ : ThreeLie.Rep R L V) (f : L ≃ₗ[R] V) :
    IsTwistedRotaBaxterOp R L V ρ (-ThreeLie.Cochain.dZeroAlt3 R L V ρ f.toLinearMap)
      f.symm.toLinearMap := by
  intro u v w
  have h2 (a b c : L) : (![a, b, c] : Fin 3 → L) 2 = c := rfl
  have hneg (a b c : L) :
      (-ThreeLie.Cochain.dZeroAlt3 R L V ρ f.toLinearMap) ![a, b, c] =
        -ThreeLie.Cochain.dZeroAlt3 R L V ρ f.toLinearMap ![a, b, c] := rfl
  simp only [LinearEquiv.coe_coe, hneg, ThreeLie.Cochain.dZeroAlt3_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h2, f.apply_symm_apply]
  have hsub :
      ρ.act (f.symm u) (f.symm v) w + ρ.act (f.symm v) (f.symm w) u +
          ρ.act (f.symm w) (f.symm u) v +
          -(ρ.act (f.symm u) (f.symm v) w + ρ.act (f.symm v) (f.symm w) u +
              ρ.act (f.symm w) (f.symm u) v - f ⦃f.symm u, f.symm v, f.symm w⦄) =
        f ⦃f.symm u, f.symm v, f.symm w⦄ := by abel
  rw [hsub, f.symm_apply_apply]

/-- Bijective-map phrasing of Proposition L471–481: if `f : L →ₗ[R] V` is bijective, its inverse
`(LinearEquiv.ofBijective f hf).symm` is `(-d f)`-twisted Rota-Baxter. -/
theorem isTwistedRotaBaxterOp_ofBijective_symm_neg_dZeroAlt3
    (ρ : ThreeLie.Rep R L V) (f : L →ₗ[R] V) (hf : Function.Bijective f) :
    IsTwistedRotaBaxterOp R L V ρ (-ThreeLie.Cochain.dZeroAlt3 R L V ρ f)
      (LinearEquiv.ofBijective f hf).symm.toLinearMap :=
  isTwistedRotaBaxterOp_symm_neg_dZeroAlt3 ρ (LinearEquiv.ofBijective f hf)

/-- Non-orphan `Fact (IsTwistedRotaBaxterOp ...)` instance for the inverse `f.symm` of any
`R`-linear equivalence `f : L ≃ₗ[R] V` with twisting 2-cocycle `-d₀ f`. -/
instance instFactIsTwistedRotaBaxterOpSymmNegDZeroAlt3 (ρ : ThreeLie.Rep R L V)
    (f : L ≃ₗ[R] V) :
    Fact (IsTwistedRotaBaxterOp R L V ρ
      (-ThreeLie.Cochain.dZeroAlt3 R L V ρ f.toLinearMap) f.symm.toLinearMap) :=
  ⟨isTwistedRotaBaxterOp_symm_neg_dZeroAlt3 ρ f⟩

end BasicOperators

/-! ### Theorem L484 (``) and Corollary L504 (``) -/

section GraphAndInduced

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Graph linear embedding `u ↦ (T u, u)` from `V` into `ThreeLie.TwistedSemidirect R L V ρ Φ`. -/
def graphEmbedding (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) :
    V →ₗ[R] ThreeLie.TwistedSemidirect R L V ρ Φ where
  toFun u := ⟨T u, u⟩
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp

@[simp, grind =] theorem graphEmbedding_fst (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (u : V) :
    (graphEmbedding R L V ρ Φ T u).fst = T u := by rfl

@[simp, grind =] theorem graphEmbedding_snd (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (u : V) :
    (graphEmbedding R L V ρ Φ T u).snd = u := by rfl

theorem graphEmbedding_injective (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) :
    Function.Injective (graphEmbedding R L V ρ Φ T) :=
  fun _ _ h ↦ congrArg ThreeLie.TwistedSemidirect.snd h

variable (R L V) in
/-- The graph `Gr(T) = {(T u, u) | u ∈ V}` as an `R`-submodule of
`ThreeLie.TwistedSemidirect R L V ρ Φ` (`main.tex` L485). -/
def graphSubmodule (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) :
    Submodule R (ThreeLie.TwistedSemidirect R L V ρ Φ) :=
  LinearMap.range (graphEmbedding R L V ρ Φ T)

/-- Membership in `graphSubmodule R L V ρ Φ T` via an explicit witness `u ∈ V`. -/
theorem mem_graphSubmodule_iff_exists {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} {p : ThreeLie.TwistedSemidirect R L V ρ Φ} :
    p ∈ graphSubmodule R L V ρ Φ T ↔
      ∃ u : V, (⟨T u, u⟩ : ThreeLie.TwistedSemidirect R L V ρ Φ) = p :=
  LinearMap.mem_range

/-- An element `(x, u)` lies in `Gr(T)` if and only if `x = T u`. -/
@[simp, grind =] theorem mem_graphSubmodule_iff {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} {p : ThreeLie.TwistedSemidirect R L V ρ Φ} :
    p ∈ graphSubmodule R L V ρ Φ T ↔ p.fst = T p.snd := by
  rw [mem_graphSubmodule_iff_exists]
  exact ⟨fun ⟨u, hu⟩ ↦ by cases p; cases hu; rfl,
    fun hp ↦ ⟨p.snd, by ext; exacts [hp.symm, rfl]⟩⟩

/-- Theorem `` (`main.tex` L484–501), closure form: `T` is a `Φ`-twisted
Rota-Baxter operator if and only if `Gr(T)` is closed under the ternary bracket of `L ⋉_Φ V`. -/
theorem isTwistedRotaBaxterOp_iff_graph_bracket_mem (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (T : V →ₗ[R] L) :
    IsTwistedRotaBaxterOp R L V ρ Φ T ↔
      ∀ x ∈ graphSubmodule R L V ρ Φ T, ∀ y ∈ graphSubmodule R L V ρ Φ T,
        ∀ z ∈ graphSubmodule R L V ρ Φ T, ⦃x, y, z⦄ ∈ graphSubmodule R L V ρ Φ T := by
  constructor
  · intro hT x hx y hy z hz
    rw [mem_graphSubmodule_iff] at hx hy hz ⊢
    simp only [ThreeLie.TwistedSemidirect.bracket_fst, ThreeLie.TwistedSemidirect.bracket_snd,
      hx, hy, hz]
    exact hT x.snd y.snd z.snd
  · intro hsub u v w
    have h := hsub ⟨T u, u⟩ (by simp) ⟨T v, v⟩ (by simp) ⟨T w, w⟩ (by simp)
    simpa only [mem_graphSubmodule_iff, ThreeLie.TwistedSemidirect.bracket_fst,
      ThreeLie.TwistedSemidirect.bracket_snd] using h

variable (R L V) in
/-- Graph 3-Lie subalgebra `Gr(T) ≤ L ⋉_Φ V` associated to a `Φ`-twisted Rota-Baxter operator `T`
(`main.tex`, Theorem ``, L484–501). -/
def graphSubalgebra (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (T : V →ₗ[R] L)
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    ThreeLie.Subalgebra R (ThreeLie.TwistedSemidirect R L V ρ Φ) where
  toSubmodule := graphSubmodule R L V ρ Φ T
  bracket_mem' {x y z} hx hy hz :=
    (isTwistedRotaBaxterOp_iff_graph_bracket_mem ρ Φ T).mp hT x hx y hy z hz

@[simp] theorem graphSubalgebra_toSubmodule (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (T : V →ₗ[R] L)
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    (graphSubalgebra R L V ρ Φ T hT).toSubmodule = graphSubmodule R L V ρ Φ T := by rfl

/-- Theorem `` (`main.tex` L484–501), bundled subalgebra form: `T` is a
`Φ`-twisted Rota-Baxter operator if and only if `Gr(T)` underlies a 3-Lie subalgebra of `L ⋉_Φ V`.
-/
theorem isTwistedRotaBaxterOp_iff_exists_graphSubalgebra (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (T : V →ₗ[R] L) :
    IsTwistedRotaBaxterOp R L V ρ Φ T ↔
      ∃ S : ThreeLie.Subalgebra R (ThreeLie.TwistedSemidirect R L V ρ Φ),
        S.toSubmodule = graphSubmodule R L V ρ Φ T := by
  rw [isTwistedRotaBaxterOp_iff_graph_bracket_mem]
  refine ⟨fun h ↦ ⟨{ toSubmodule := graphSubmodule R L V ρ Φ T
                     bracket_mem' := fun hx hy hz ↦ h _ hx _ hy _ hz }, rfl⟩, ?_⟩
  rintro ⟨S, hS⟩ x hx y hy z hz
  rw [← hS] at hx hy hz ⊢
  exact S.bracket_mem hx hy hz

variable (R L V) in
/-- Ternary bracket `[u, v, w]_T = ρ(T u, T v)w + ρ(T v, T w)u + ρ(T w, T u)v + Φ(T u, T v, T w)`
induced on `V` by an operator `T : V →ₗ[R] L` (`main.tex`, Corollary ``,
eq. ``, L507–509). -/
def inducedBracket (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (u v w : V) : V :=
  ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v + Φ ![T u, T v, T w]

/-- Definitional formula for `inducedBracket`. -/
theorem inducedBracket_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (u v w : V) :
    inducedBracket R L V ρ Φ T u v w =
      ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v + Φ ![T u, T v, T w] := by
  rfl

/-- `T` intertwines `inducedBracket` with the bracket of `L` whenever `T` is `Φ`-twisted
Rota-Baxter. -/
theorem IsTwistedRotaBaxterOp.map_inducedBracket {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} (hT : IsTwistedRotaBaxterOp R L V ρ Φ T)
    (u v w : V) :
    T (inducedBracket R L V ρ Φ T u v w) = ⦃T u, T v, T w⦄ :=
  (hT u v w).symm

variable (R L V) in
/-- Single-field wrapper equipping `V` with the 3-Lie algebra structure `[·, ·, ·]_T` induced by a
`Φ`-twisted Rota-Baxter operator `T : V →ₗ[R] L` (`main.tex`, Corollary ``,
L504–511). -/
structure InducedThreeLie (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) where
  /-- Underlying vector in `V`. -/
  val : V

namespace InducedThreeLie

@[ext] theorem ext {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    {x y : InducedThreeLie R L V ρ Φ T} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

section ModuleStructure

variable {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}

/-- Zero element of `InducedThreeLie`. -/
instance instZero : Zero (InducedThreeLie R L V ρ Φ T) := ⟨⟨0⟩⟩
/-- Addition on `InducedThreeLie`. -/
instance instAdd : Add (InducedThreeLie R L V ρ Φ T) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `InducedThreeLie`. -/
instance instNeg : Neg (InducedThreeLie R L V ρ Φ T) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `InducedThreeLie`. -/
instance instSub : Sub (InducedThreeLie R L V ρ Φ T) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- `ℕ`-scalar multiplication on `InducedThreeLie`. -/
instance instSMulNat : SMul ℕ (InducedThreeLie R L V ρ Φ T) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- `ℤ`-scalar multiplication on `InducedThreeLie`. -/
instance instSMulInt : SMul ℤ (InducedThreeLie R L V ρ Φ T) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
/-- `R`-scalar multiplication on `InducedThreeLie`. -/
instance instSMul : SMul R (InducedThreeLie R L V ρ Φ T) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
/-- Default `Inhabited` instance on `InducedThreeLie`. -/
instance instInhabited : Inhabited (InducedThreeLie R L V ρ Φ T) := ⟨0⟩

@[simp] theorem zero_val : (0 : InducedThreeLie R L V ρ Φ T).val = 0 := by rfl
@[simp] theorem add_val (x y : InducedThreeLie R L V ρ Φ T) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : InducedThreeLie R L V ρ Φ T) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : InducedThreeLie R L V ρ Φ T) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : R) (x : InducedThreeLie R L V ρ Φ T) : (r • x).val = r • x.val := by
  rfl

theorem val_injective :
    Function.Injective (val : InducedThreeLie R L V ρ Φ T → V) :=
  fun _ _ h ↦ ext h

/-- Additive commutative group structure on `InducedThreeLie`. -/
instance instAddCommGroup : AddCommGroup (InducedThreeLie R L V ρ Φ T) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `InducedThreeLie`. -/
instance instModule : Module R (InducedThreeLie R L V ρ Φ T) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear identification of `InducedThreeLie R L V ρ Φ T` with `V`. -/
def toModule : InducedThreeLie R L V ρ Φ T ≃ₗ[R] V where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toModule_apply (x : InducedThreeLie R L V ρ Φ T) :
    toModule x = x.val := by rfl

@[simp, grind =] theorem toModule_symm_val (u : V) :
    (toModule.symm u : InducedThreeLie R L V ρ Φ T).val = u := by rfl

end ModuleStructure

section ThreeLieStructure

variable {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}

/-- Explicit constructor equipping `InducedThreeLie R L V ρ Φ T` with its induced `ThreeLie.Ring`
structure (`main.tex`, Corollary ``, L504–511), proved via the graph embedding
into `TwistedSemidirect R L V ρ Φ`. -/
@[expose, instance_reducible]
def inducedThreeLieRing (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ)
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    ThreeLie.Ring (InducedThreeLie R L V ρ Φ T) where
  toAddCommGroup := inferInstance
  bracket x y z := ⟨inducedBracket R L V ρ Φ T x.val y.val z.val⟩
  add_bracket x₁ x₂ y z := ext <| by
    have : Fact (ThreeLie.IsCocycle2 R L V ρ Φ) := ⟨hΦ⟩
    let g : InducedThreeLie R L V ρ Φ T → ThreeLie.TwistedSemidirect R L V ρ Φ :=
      fun x ↦ ⟨T x.val, x.val⟩
    have hg_br : ∀ a b c : InducedThreeLie R L V ρ Φ T,
        ⦃g a, g b, g c⦄ = g ⟨inducedBracket R L V ρ Φ T a.val b.val c.val⟩ :=
      fun a b c ↦ ThreeLie.TwistedSemidirect.ext (hT a.val b.val c.val) rfl
    have h := congrArg ThreeLie.TwistedSemidirect.snd
      (ThreeLie.Ring.add_bracket (g x₁) (g x₂) (g y) (g z))
    have hg_add : g (x₁ + x₂) = g x₁ + g x₂ := by ext <;> simp [g]
    rw [← hg_add, hg_br, hg_br, hg_br] at h
    exact h
  bracket_add_mid x y₁ y₂ z := ext <| by
    have : Fact (ThreeLie.IsCocycle2 R L V ρ Φ) := ⟨hΦ⟩
    let g : InducedThreeLie R L V ρ Φ T → ThreeLie.TwistedSemidirect R L V ρ Φ :=
      fun x ↦ ⟨T x.val, x.val⟩
    have hg_br : ∀ a b c : InducedThreeLie R L V ρ Φ T,
        ⦃g a, g b, g c⦄ = g ⟨inducedBracket R L V ρ Φ T a.val b.val c.val⟩ :=
      fun a b c ↦ ThreeLie.TwistedSemidirect.ext (hT a.val b.val c.val) rfl
    have h := congrArg ThreeLie.TwistedSemidirect.snd
      (ThreeLie.Ring.bracket_add_mid (g x) (g y₁) (g y₂) (g z))
    have hg_add : g (y₁ + y₂) = g y₁ + g y₂ := by ext <;> simp [g]
    rw [← hg_add, hg_br, hg_br, hg_br] at h
    exact h
  bracket_add_right x y z₁ z₂ := ext <| by
    have : Fact (ThreeLie.IsCocycle2 R L V ρ Φ) := ⟨hΦ⟩
    let g : InducedThreeLie R L V ρ Φ T → ThreeLie.TwistedSemidirect R L V ρ Φ :=
      fun x ↦ ⟨T x.val, x.val⟩
    have hg_br : ∀ a b c : InducedThreeLie R L V ρ Φ T,
        ⦃g a, g b, g c⦄ = g ⟨inducedBracket R L V ρ Φ T a.val b.val c.val⟩ :=
      fun a b c ↦ ThreeLie.TwistedSemidirect.ext (hT a.val b.val c.val) rfl
    have h := congrArg ThreeLie.TwistedSemidirect.snd
      (ThreeLie.Ring.bracket_add_right (g x) (g y) (g z₁) (g z₂))
    have hg_add : g (z₁ + z₂) = g z₁ + g z₂ := by ext <;> simp [g]
    rw [← hg_add, hg_br, hg_br, hg_br] at h
    exact h
  bracket_self_left x z := ext <| by
    have : Fact (ThreeLie.IsCocycle2 R L V ρ Φ) := ⟨hΦ⟩
    let g : InducedThreeLie R L V ρ Φ T → ThreeLie.TwistedSemidirect R L V ρ Φ :=
      fun x ↦ ⟨T x.val, x.val⟩
    have hg_br : ∀ a b c : InducedThreeLie R L V ρ Φ T,
        ⦃g a, g b, g c⦄ = g ⟨inducedBracket R L V ρ Φ T a.val b.val c.val⟩ :=
      fun a b c ↦ ThreeLie.TwistedSemidirect.ext (hT a.val b.val c.val) rfl
    have h := congrArg ThreeLie.TwistedSemidirect.snd
      (ThreeLie.Ring.bracket_self_left (g x) (g z))
    rw [hg_br] at h
    exact h
  bracket_self_right x y := ext <| by
    have : Fact (ThreeLie.IsCocycle2 R L V ρ Φ) := ⟨hΦ⟩
    let g : InducedThreeLie R L V ρ Φ T → ThreeLie.TwistedSemidirect R L V ρ Φ :=
      fun x ↦ ⟨T x.val, x.val⟩
    have hg_br : ∀ a b c : InducedThreeLie R L V ρ Φ T,
        ⦃g a, g b, g c⦄ = g ⟨inducedBracket R L V ρ Φ T a.val b.val c.val⟩ :=
      fun a b c ↦ ThreeLie.TwistedSemidirect.ext (hT a.val b.val c.val) rfl
    have h := congrArg ThreeLie.TwistedSemidirect.snd
      (ThreeLie.Ring.bracket_self_right (g x) (g y))
    rw [hg_br] at h
    exact h
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := ext <| by
    have : Fact (ThreeLie.IsCocycle2 R L V ρ Φ) := ⟨hΦ⟩
    let g : InducedThreeLie R L V ρ Φ T → ThreeLie.TwistedSemidirect R L V ρ Φ :=
      fun x ↦ ⟨T x.val, x.val⟩
    have hg_br : ∀ a b c : InducedThreeLie R L V ρ Φ T,
        ⦃g a, g b, g c⦄ = g ⟨inducedBracket R L V ρ Φ T a.val b.val c.val⟩ :=
      fun a b c ↦ ThreeLie.TwistedSemidirect.ext (hT a.val b.val c.val) rfl
    have h := congrArg ThreeLie.TwistedSemidirect.snd
      (ThreeLie.Ring.fundamental_identity (g x₁) (g x₂) (g x₃) (g x₄) (g x₅))
    simp only [hg_br, ThreeLie.TwistedSemidirect.add_snd] at h
    exact h

/-- `ThreeLie.Ring` instance on `InducedThreeLie R L V ρ Φ T` under `[Fact (IsCocycle2 ...)]` and
`[Fact (IsTwistedRotaBaxterOp ...)]`. -/
instance instThreeLieRing [hΦ : Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ThreeLie.Ring (InducedThreeLie R L V ρ Φ T) :=
  inducedThreeLieRing hΦ.out hT.out

/-- Explicit constructor equipping `InducedThreeLie R L V ρ Φ T` with its induced
`ThreeLie.Algebra R` structure (`main.tex`, Corollary ``, L504–511). -/
@[expose, instance_reducible]
def inducedThreeLieAlgebra (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ)
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    @ThreeLie.Algebra R (InducedThreeLie R L V ρ Φ T) _ (inducedThreeLieRing hΦ hT) :=
  let _ : ThreeLie.Ring (InducedThreeLie R L V ρ Φ T) := inducedThreeLieRing hΦ hT
  { toModule := inferInstance
    smul_bracket := fun r x y z ↦ ext <| by
      change inducedBracket R L V ρ Φ T (r • x.val) y.val z.val =
        r • inducedBracket R L V ρ Φ T x.val y.val z.val
      have h := Φ.map_update_smul ![T x.val, T y.val, T z.val] 0 r (T x.val)
      rw [update_cons3_zero, update_cons3_zero] at h
      simp only [inducedBracket, map_smul, ρ.act_smul_left, ρ.act_smul_right,
        LinearMap.smul_apply, h, smul_add] }

/-- `ThreeLie.Algebra R` instance on `InducedThreeLie R L V ρ Φ T`. -/
instance instThreeLieAlgebra [hΦ : Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ThreeLie.Algebra R (InducedThreeLie R L V ρ Φ T) :=
  inducedThreeLieAlgebra hΦ.out hT.out

@[simp, grind =] theorem bracket_val [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x y z : InducedThreeLie R L V ρ Φ T) :
    ⦃x, y, z⦄.val =
      ρ.act (T x.val) (T y.val) z.val + ρ.act (T y.val) (T z.val) x.val +
        ρ.act (T z.val) (T x.val) y.val + Φ ![T x.val, T y.val, T z.val] := by rfl

theorem bracket_val_eq_inducedBracket [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x y z : InducedThreeLie R L V ρ Φ T) :
    ⦃x, y, z⦄.val = inducedBracket R L V ρ Φ T x.val y.val z.val := by rfl

/-- Corollary `` (`main.tex` L510): `T` is a 3-Lie algebra homomorphism from
`(V, [·, ·, ·]_T)` to `(L, [·, ·, ·]_L)`. -/
def toHom [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ThreeLie.Hom R (InducedThreeLie R L V ρ Φ T) L where
  toLinearMap := T.comp toModule.toLinearMap
  map_bracket' x y z := (hT.out x.val y.val z.val).symm

@[simp, grind =] theorem toHom_apply [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (x : InducedThreeLie R L V ρ Φ T) :
    toHom x = T x.val := by rfl

/-- Canonical 3-Lie algebra isomorphism between `(V, [·, ·, ·]_T)` and the graph subalgebra
`Gr(T) ≤ L ⋉_Φ V` (`main.tex` L503–511). -/
def equivGraphSubalgebra [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ThreeLie.Equiv R (InducedThreeLie R L V ρ Φ T) (graphSubalgebra R L V ρ Φ T hT.out) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨⟨T x.val, x.val⟩, mem_graphSubmodule_iff.mpr rfl⟩
      invFun := fun p ↦ ⟨p.1.snd⟩
      left_inv := fun _ ↦ by rfl
      right_inv := fun p ↦ Subtype.ext <| by
        have hp : p.1.fst = T p.1.snd := mem_graphSubmodule_iff.mp p.2
        ext; exacts [hp.symm, rfl]
      map_add' := fun x y ↦ Subtype.ext <|
        ThreeLie.TwistedSemidirect.ext (map_add T x.val y.val) rfl
      map_smul' := fun r x ↦ Subtype.ext <|
        ThreeLie.TwistedSemidirect.ext (map_smul T r x.val) rfl }
  map_bracket' x y z := Subtype.ext <| by
    ext
    · exact (hT.out x.val y.val z.val).symm
    · rfl

end ThreeLieStructure

end InducedThreeLie

end GraphAndInduced

/-! ### Proposition L519, Definition L535, Proposition L540, and Proposition L551 -/

section AdmissibleCocycles

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

/-- Subtracting a 1-coboundary `d f` preserves the 2-cocycle property (`main.tex` L520). -/
theorem isCocycle2_sub_dZeroAlt3 {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ) (f : L →ₗ[R] V) :
    ThreeLie.IsCocycle2 R L V ρ (Φ - ThreeLie.Cochain.dZeroAlt3 R L V ρ f) :=
  hΦ.sub (ThreeLie.isCocycle2_d_zero ρ f)

/-- Proposition `` (`main.tex` L515–533): the block-lower-triangular shear map
`Ψ_f(x, u) = (x, f x + u)` is an isomorphism of 3-Lie algebras from `L ⋉_Φ V` to
`L ⋉_{(Φ - d f)} V`. -/
def psiShearEquiv {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} (f : L →ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (ThreeLie.IsCocycle2 R L V ρ (Φ - ThreeLie.Cochain.dZeroAlt3 R L V ρ f))] :
    ThreeLie.Equiv R (ThreeLie.TwistedSemidirect R L V ρ Φ)
      (ThreeLie.TwistedSemidirect R L V ρ (Φ - ThreeLie.Cochain.dZeroAlt3 R L V ρ f)) where
  toLinearEquiv :=
    { toFun := fun p ↦ ⟨p.fst, f p.fst + p.snd⟩
      invFun := fun q ↦ ⟨q.fst, q.snd - f q.fst⟩
      left_inv := fun p ↦ ThreeLie.TwistedSemidirect.ext rfl (add_sub_cancel_left (f p.fst) p.snd)
      right_inv := fun q ↦ ThreeLie.TwistedSemidirect.ext rfl
        ((add_comm (f q.fst) _).trans (sub_add_cancel q.snd (f q.fst)))
      map_add' := fun _ _ ↦ by
        refine ThreeLie.TwistedSemidirect.ext rfl ?_
        simp only [ThreeLie.TwistedSemidirect.add_fst, ThreeLie.TwistedSemidirect.add_snd, map_add]
        abel
      map_smul' := fun _ _ ↦ by
        refine ThreeLie.TwistedSemidirect.ext rfl ?_
        simp [smul_add] }
  map_bracket' p q r := by
    refine ThreeLie.TwistedSemidirect.ext rfl ?_
    have h2 : (![p.fst, q.fst, r.fst] : Fin 3 → L) 2 = r.fst := rfl
    have hsub : (Φ - ThreeLie.Cochain.dZeroAlt3 R L V ρ f) ![p.fst, q.fst, r.fst] =
        Φ ![p.fst, q.fst, r.fst] -
          ThreeLie.Cochain.dZeroAlt3 R L V ρ f ![p.fst, q.fst, r.fst] := rfl
    simp only [ThreeLie.TwistedSemidirect.bracket_fst, ThreeLie.TwistedSemidirect.bracket_snd,
      hsub, ThreeLie.Cochain.dZeroAlt3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2,
      map_add]
    abel

@[simp] theorem psiShearEquiv_fst {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    (f : L →ₗ[R] V) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (ThreeLie.IsCocycle2 R L V ρ (Φ - ThreeLie.Cochain.dZeroAlt3 R L V ρ f))]
    (p : ThreeLie.TwistedSemidirect R L V ρ Φ) :
    (psiShearEquiv f p).fst = p.fst := by rfl

@[simp] theorem psiShearEquiv_snd {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    (f : L →ₗ[R] V) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (ThreeLie.IsCocycle2 R L V ρ (Φ - ThreeLie.Cochain.dZeroAlt3 R L V ρ f))]
    (p : ThreeLie.TwistedSemidirect R L V ρ Φ) :
    (psiShearEquiv f p).snd = f p.fst + p.snd := by rfl

/-- Specialization of `psiShearEquiv` when `d f = 0` (`Φ - d f = Φ`), yielding a 3-Lie algebra
automorphism `Ψ_f` of `L ⋉_Φ V` (`main.tex` L545–546). -/
def psiShearAuto {ρ : ThreeLie.Rep R L V} (Φ : L [⋀^Fin 3]→ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {f : L →ₗ[R] V}
    (hd : ThreeLie.Cochain.dZeroAlt3 R L V ρ f = 0) :
    ThreeLie.Equiv R (ThreeLie.TwistedSemidirect R L V ρ Φ)
      (ThreeLie.TwistedSemidirect R L V ρ Φ) where
  toLinearEquiv :=
    { toFun := fun p ↦ ⟨p.fst, f p.fst + p.snd⟩
      invFun := fun q ↦ ⟨q.fst, q.snd - f q.fst⟩
      left_inv := fun p ↦ ThreeLie.TwistedSemidirect.ext rfl (add_sub_cancel_left (f p.fst) p.snd)
      right_inv := fun q ↦ ThreeLie.TwistedSemidirect.ext rfl
        ((add_comm (f q.fst) _).trans (sub_add_cancel q.snd (f q.fst)))
      map_add' := fun _ _ ↦ by
        refine ThreeLie.TwistedSemidirect.ext rfl ?_
        simp only [ThreeLie.TwistedSemidirect.add_fst, ThreeLie.TwistedSemidirect.add_snd, map_add]
        abel
      map_smul' := fun _ _ ↦ by
        refine ThreeLie.TwistedSemidirect.ext rfl ?_
        simp [smul_add] }
  map_bracket' p q r := by
    refine ThreeLie.TwistedSemidirect.ext rfl ?_
    have h0 := AlternatingMap.congr_fun hd ![p.fst, q.fst, r.fst]
    have h2 : (![p.fst, q.fst, r.fst] : Fin 3 → L) 2 = r.fst := rfl
    have hz : (0 : L [⋀^Fin 3]→ₗ[R] V) ![p.fst, q.fst, r.fst] = 0 := rfl
    rw [hz, ThreeLie.Cochain.dZeroAlt3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2] at h0
    have hf : f ⦃p.fst, q.fst, r.fst⦄ =
        ρ.act p.fst q.fst (f r.fst) + ρ.act q.fst r.fst (f p.fst) +
          ρ.act r.fst p.fst (f q.fst) := (sub_eq_zero.mp h0).symm
    simp only [ThreeLie.TwistedSemidirect.bracket_fst, ThreeLie.TwistedSemidirect.bracket_snd,
      hf, map_add]
    abel

@[simp] theorem psiShearAuto_fst {ρ : ThreeLie.Rep R L V} (Φ : L [⋀^Fin 3]→ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {f : L →ₗ[R] V}
    (hd : ThreeLie.Cochain.dZeroAlt3 R L V ρ f = 0)
    (p : ThreeLie.TwistedSemidirect R L V ρ Φ) :
    (psiShearAuto Φ hd p).fst = p.fst := by rfl

@[simp] theorem psiShearAuto_snd {ρ : ThreeLie.Rep R L V} (Φ : L [⋀^Fin 3]→ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {f : L →ₗ[R] V}
    (hd : ThreeLie.Cochain.dZeroAlt3 R L V ρ f = 0)
    (p : ThreeLie.TwistedSemidirect R L V ρ Φ) :
    (psiShearAuto Φ hd p).snd = f p.fst + p.snd := by rfl

variable (R L V) in
/-- Definition L535–538: a linear map `f : L →ₗ[R] V` is a `T`-admissible 1-cocycle of `L` with
coefficients in `(V; ρ)` if `d f = 0` in 3-Lie cohomology and `Id_V + f ∘ T : V →ₗ[R] V` is
invertible (bijective). -/
def IsAdmissibleCocycle1 (ρ : ThreeLie.Rep R L V) (T : V →ₗ[R] L) (f : L →ₗ[R] V) : Prop :=
  ThreeLie.Cochain.d R L V ρ 0 ((ThreeLie.Cochain.zeroEquiv R L V).symm f) = 0 ∧
    Function.Bijective (LinearMap.id (R := R) (M := V) + f.comp T)

/-- Definitional unfolding of `IsAdmissibleCocycle1`. -/
theorem isAdmissibleCocycle1_def (ρ : ThreeLie.Rep R L V) (T : V →ₗ[R] L) (f : L →ₗ[R] V) :
    IsAdmissibleCocycle1 R L V ρ T f =
      (ThreeLie.Cochain.d R L V ρ 0 ((ThreeLie.Cochain.zeroEquiv R L V).symm f) = 0 ∧
        Function.Bijective (LinearMap.id (R := R) (M := V) + f.comp T)) := by rfl

/-- Characterization of `IsAdmissibleCocycle1` via `ThreeLie.Cochain.dZeroAlt3`. -/
@[simp, grind =] theorem isAdmissibleCocycle1_iff_dZeroAlt3 (ρ : ThreeLie.Rep R L V)
    (T : V →ₗ[R] L) (f : L →ₗ[R] V) :
    IsAdmissibleCocycle1 R L V ρ T f ↔
      ThreeLie.Cochain.dZeroAlt3 R L V ρ f = 0 ∧
        Function.Bijective (LinearMap.id (R := R) (M := V) + f.comp T) := by
  rw [IsAdmissibleCocycle1, ← ThreeLie.Cochain.alt3ToCochain_dZeroAlt3]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hz : (0 : L [⋀^Fin 3]→ₗ[R] V) v = 0 := rfl
  rw [hz, hv, ← ThreeLie.Cochain.alt3ToCochain_ιMulti
    (ThreeLie.Cochain.dZeroAlt3 R L V ρ f) (v 0) (v 1) (v 2), h]
  rfl

/-- Alternating 1-cocycle identity `dZeroAlt3 R L V ρ f = 0` extracted from `IsAdmissibleCocycle1`.
-/
theorem IsAdmissibleCocycle1.dZeroAlt3_eq_zero {ρ : ThreeLie.Rep R L V} {T : V →ₗ[R] L}
    {f : L →ₗ[R] V} (hf : IsAdmissibleCocycle1 R L V ρ T f) :
    ThreeLie.Cochain.dZeroAlt3 R L V ρ f = 0 :=
  (isAdmissibleCocycle1_iff_dZeroAlt3 ρ T f).mp hf |>.1

/-- Pointwise 1-cocycle identity extracted from `IsAdmissibleCocycle1`. -/
theorem IsAdmissibleCocycle1.map_bracket {ρ : ThreeLie.Rep R L V} {T : V →ₗ[R] L} {f : L →ₗ[R] V}
    (hf : IsAdmissibleCocycle1 R L V ρ T f) (x y z : L) :
    f ⦃x, y, z⦄ = ρ.act x y (f z) + ρ.act y z (f x) + ρ.act z x (f y) := by
  have h := AlternatingMap.congr_fun hf.dZeroAlt3_eq_zero ![x, y, z]
  have h2 : (![x, y, z] : Fin 3 → L) 2 = z := rfl
  have hz : (0 : L [⋀^Fin 3]→ₗ[R] V) ![x, y, z] = 0 := rfl
  rw [hz, ThreeLie.Cochain.dZeroAlt3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2] at h
  exact (sub_eq_zero.mp h).symm

/-- Linear automorphism `Id_V + f ∘ T : V ≃ₗ[R] V` associated to a `T`-admissible 1-cocycle `f`. -/
noncomputable def IsAdmissibleCocycle1.admissibleEquiv {ρ : ThreeLie.Rep R L V} {T : V →ₗ[R] L}
    {f : L →ₗ[R] V} (hf : IsAdmissibleCocycle1 R L V ρ T f) : V ≃ₗ[R] V :=
  LinearEquiv.ofBijective (LinearMap.id (R := R) (M := V) + f.comp T) hf.2

@[simp, grind =] theorem IsAdmissibleCocycle1.admissibleEquiv_apply {ρ : ThreeLie.Rep R L V}
    {T : V →ₗ[R] L} {f : L →ₗ[R] V} (hf : IsAdmissibleCocycle1 R L V ρ T f) (u : V) :
    hf.admissibleEquiv u = u + f (T u) := by rfl

/-- Deformed operator `T_f := T ∘ (Id_V + f ∘ T)⁻¹ : V →ₗ[R] L` constructed from a `T`-admissible
1-cocycle `f` (`main.tex`, Proposition L540–543). -/
noncomputable def twistedOpOfAdmissible {ρ : ThreeLie.Rep R L V} {T : V →ₗ[R] L} {f : L →ₗ[R] V}
    (hf : IsAdmissibleCocycle1 R L V ρ T f) : V →ₗ[R] L :=
  T.comp hf.admissibleEquiv.symm.toLinearMap

@[simp, grind =] theorem twistedOpOfAdmissible_apply {ρ : ThreeLie.Rep R L V} {T : V →ₗ[R] L}
    {f : L →ₗ[R] V} (hf : IsAdmissibleCocycle1 R L V ρ T f) (u : V) :
    twistedOpOfAdmissible hf u = T (hf.admissibleEquiv.symm u) := by rfl

theorem twistedOpOfAdmissible_admissibleEquiv {ρ : ThreeLie.Rep R L V} {T : V →ₗ[R] L}
    {f : L →ₗ[R] V} (hf : IsAdmissibleCocycle1 R L V ρ T f) (u : V) :
    twistedOpOfAdmissible hf (hf.admissibleEquiv u) = T u := by
  rw [twistedOpOfAdmissible_apply, hf.admissibleEquiv.symm_apply_apply]

/-- Key geometric step in Proposition L540–548 (`main.tex` L545–547): when `f` is a `T`-admissible
1-cocycle, the shear automorphism `Ψ_f` of `L ⋉_Φ V` maps `Gr(T)` onto `Gr(T_f)`. -/
theorem map_psiShearAuto_graphSubmodule {ρ : ThreeLie.Rep R L V} (Φ : L [⋀^Fin 3]→ₗ[R] V)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {T : V →ₗ[R] L} {f : L →ₗ[R] V}
    (hf : IsAdmissibleCocycle1 R L V ρ T f) :
    (graphSubmodule R L V ρ Φ T).map
        (psiShearAuto Φ hf.dZeroAlt3_eq_zero).toLinearEquiv.toLinearMap =
      graphSubmodule R L V ρ Φ (twistedOpOfAdmissible hf) := by
  ext p
  rw [Submodule.mem_map, mem_graphSubmodule_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_graphSubmodule_iff] at hq
    change (psiShearAuto Φ hf.dZeroAlt3_eq_zero q).fst =
      twistedOpOfAdmissible hf (psiShearAuto Φ hf.dZeroAlt3_eq_zero q).snd
    rw [psiShearAuto_fst, psiShearAuto_snd, hq, twistedOpOfAdmissible_apply]
    have heq : f (T q.snd) + q.snd = hf.admissibleEquiv q.snd := by
      rw [hf.admissibleEquiv_apply, add_comm]
    rw [heq, hf.admissibleEquiv.symm_apply_apply]
  · intro hp
    let u : V := hf.admissibleEquiv.symm p.snd
    refine ⟨⟨T u, u⟩, by simp, ?_⟩
    ext
    · exact hp.symm
    · change f (T u) + u = p.snd
      have heq : f (T u) + u = hf.admissibleEquiv u := by
        rw [hf.admissibleEquiv_apply, add_comm]
      rw [heq]
      exact hf.admissibleEquiv.apply_symm_apply p.snd

/-- Proposition L540–548 (`main.tex`): if `T` is a `Φ`-twisted Rota-Baxter operator and `f` is a
`T`-admissible 1-cocycle, then `T_f = T ∘ (Id_V + f ∘ T)⁻¹` is a `Φ`-twisted Rota-Baxter operator,
proved via `Ψ_f(Gr(T)) = Gr(T_f)` in `L ⋉_Φ V`. -/
theorem isTwistedRotaBaxterOp_twistedOpOfAdmissible {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {T : V →ₗ[R] L}
    {f : L →ₗ[R] V} (hT : IsTwistedRotaBaxterOp R L V ρ Φ T)
    (hf : IsAdmissibleCocycle1 R L V ρ T f) :
    IsTwistedRotaBaxterOp R L V ρ Φ (twistedOpOfAdmissible hf) := by
  rw [isTwistedRotaBaxterOp_iff_graph_bracket_mem, ← map_psiShearAuto_graphSubmodule Φ hf]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
  refine ⟨⦃p, q, r⦄, (isTwistedRotaBaxterOp_iff_graph_bracket_mem ρ Φ T).mp hT p hp q hq r hr, ?_⟩
  exact (psiShearAuto Φ hf.dZeroAlt3_eq_zero).map_bracket p q r

/-- Explicit bracket intertwining calculation from Proposition L551–567 (`main.tex` L556–565):
`Id_V + f ∘ T` intertwines `[·, ·, ·]_T` with `[·, ·, ·]_{T_f}`. -/
theorem admissibleEquiv_inducedBracket {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} {f : L →ₗ[R] V} (hT : IsTwistedRotaBaxterOp R L V ρ Φ T)
    (hf : IsAdmissibleCocycle1 R L V ρ T f) (u v w : V) :
    inducedBracket R L V ρ Φ (twistedOpOfAdmissible hf)
        (hf.admissibleEquiv u) (hf.admissibleEquiv v) (hf.admissibleEquiv w) =
      hf.admissibleEquiv (inducedBracket R L V ρ Φ T u v w) := by
  rw [inducedBracket_def,
    twistedOpOfAdmissible_admissibleEquiv,
    twistedOpOfAdmissible_admissibleEquiv,
    twistedOpOfAdmissible_admissibleEquiv,
    hf.admissibleEquiv_apply (inducedBracket R L V ρ Φ T u v w),
    hT.map_inducedBracket u v w,
    hf.map_bracket (T u) (T v) (T w)]
  simp only [inducedBracket_def, hf.admissibleEquiv_apply, map_add]
  abel

/-- Proposition L551–567 (`main.tex`): for a `Φ`-twisted Rota-Baxter operator `T` and a
`T`-admissible 1-cocycle `f`, `Id_V + f ∘ T` is an isomorphism of 3-Lie algebras from
`(V, [·, ·, ·]_T)` to `(V, [·, ·, ·]_{T_f})`. -/
noncomputable def inducedThreeLieEquivOfAdmissible {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {T : V →ₗ[R] L}
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] {f : L →ₗ[R] V}
    (hf : IsAdmissibleCocycle1 R L V ρ T f) :
    let _ : Fact (IsTwistedRotaBaxterOp R L V ρ Φ (twistedOpOfAdmissible hf)) :=
      ⟨isTwistedRotaBaxterOp_twistedOpOfAdmissible hT.out hf⟩
    ThreeLie.Equiv R (InducedThreeLie R L V ρ Φ T)
      (InducedThreeLie R L V ρ Φ (twistedOpOfAdmissible hf)) :=
  let _ : Fact (IsTwistedRotaBaxterOp R L V ρ Φ (twistedOpOfAdmissible hf)) :=
    ⟨isTwistedRotaBaxterOp_twistedOpOfAdmissible hT.out hf⟩
  { toLinearEquiv :=
      InducedThreeLie.toModule.trans (hf.admissibleEquiv.trans InducedThreeLie.toModule.symm)
    map_bracket' := fun x y z ↦ InducedThreeLie.ext <|
      (admissibleEquiv_inducedBracket hT.out hf x.val y.val z.val).symm }

@[simp] theorem inducedThreeLieEquivOfAdmissible_val {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] {T : V →ₗ[R] L}
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] {f : L →ₗ[R] V}
    (hf : IsAdmissibleCocycle1 R L V ρ T f) (x : InducedThreeLie R L V ρ Φ T) :
    (inducedThreeLieEquivOfAdmissible hf x).val = x.val + f (T x.val) := by rfl

end AdmissibleCocycles

/-! ### Homomorphisms and Isomorphisms of `Φ`-Twisted Rota-Baxter Operators (Definition L734–744) -/

section Morphisms

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Unbundled predicate for a homomorphism `(φ, ψ)` of `Φ`-twisted Rota-Baxter operators from `T` to
`T'` (`main.tex`, Definition L734–744, conditions ``, ``,
``). -/
def IsTwistedRBHom (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T T' : V →ₗ[R] L)
    (φ : ThreeLie.Hom R L L) (ψ : V →ₗ[R] V) : Prop :=
  φ.toLinearMap.comp T = T'.comp ψ ∧
    (∀ x y : L, ∀ u : V, ψ (ρ.act x y u) = ρ.act (φ x) (φ y) (ψ u)) ∧
    ψ.compAlternatingMap Φ = Φ.compLinearMap φ.toLinearMap

/-- Definitional unfolding of `IsTwistedRBHom`. -/
theorem isTwistedRBHom_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T T' : V →ₗ[R] L)
    (φ : ThreeLie.Hom R L L) (ψ : V →ₗ[R] V) :
    IsTwistedRBHom R L V ρ Φ T T' φ ψ =
      (φ.toLinearMap.comp T = T'.comp ψ ∧
        (∀ x y : L, ∀ u : V, ψ (ρ.act x y u) = ρ.act (φ x) (φ y) (ψ u)) ∧
        ψ.compAlternatingMap Φ = Φ.compLinearMap φ.toLinearMap) := by rfl

/-- Pointwise characterization of `IsTwistedRBHom` matching equations `(12)`–`(14)` in `main.tex`
L739–741. -/
@[simp, grind =] theorem isTwistedRBHom_iff (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T T' : V →ₗ[R] L) (φ : ThreeLie.Hom R L L) (ψ : V →ₗ[R] V) :
    IsTwistedRBHom R L V ρ Φ T T' φ ψ ↔
      (∀ u : V, φ (T u) = T' (ψ u)) ∧
        (∀ x y : L, ∀ u : V, ψ (ρ.act x y u) = ρ.act (φ x) (φ y) (ψ u)) ∧
        (∀ x y z : L, ψ (Φ ![x, y, z]) = Φ ![φ x, φ y, φ z]) := by
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · exact ⟨fun h u ↦ LinearMap.congr_fun h u, fun h ↦ LinearMap.ext h⟩
  · constructor
    · intro h x y z
      have hv := AlternatingMap.congr_fun h ![x, y, z]
      change ψ (Φ ![x, y, z]) = Φ (fun i ↦ φ (![x, y, z] i)) at hv
      have hcomp : (fun i ↦ φ (![x, y, z] i)) = ![φ x, φ y, φ z] := by
        ext i; fin_cases i <;> rfl
      rwa [hcomp] at hv
    · intro h
      ext v
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      change ψ (Φ v) = Φ (fun i ↦ φ (v i))
      have hcomp : (fun i ↦ φ (v i)) = ![φ (v 0), φ (v 1), φ (v 2)] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp, ← h (v 0) (v 1) (v 2), ← hv]

variable (R L V) in
/-- Bundled homomorphism `(φ, ψ)` of `Φ`-twisted Rota-Baxter operators from `T` to `T'`
(`main.tex`, Definition L734–742). -/
@[ext]
structure TwistedRBHom (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T T' : V →ₗ[R] L) where
  /-- Endomorphism `φ : L → L` of the base 3-Lie algebra `L`. -/
  fst : ThreeLie.Hom R L L
  /-- Endomorphism `ψ : V →ₗ[R] V` of the representation module `V`. -/
  snd : V →ₗ[R] V
  /-- Condition ``: `φ ∘ T = T' ∘ ψ`. -/
  comm_op' : fst.toLinearMap.comp T = T'.comp snd
  /-- Condition ``: `ψ (ρ(x, y) u) = ρ(φ x, φ y) (ψ u)`. -/
  map_act' : ∀ x y : L, ∀ u : V, snd (ρ.act x y u) = ρ.act (fst x) (fst y) (snd u)
  /-- Condition ``: `ψ ∘ Φ = Φ ∘ (φ ⊗ φ ⊗ φ)`. -/
  map_cocycle' : snd.compAlternatingMap Φ = Φ.compLinearMap fst.toLinearMap

namespace TwistedRBHom

variable {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}

/-- Pointwise operator commutation `φ (T u) = T' (ψ u)` (``). -/
@[simp, grind =] theorem comm_op {T T' : V →ₗ[R] L} (f : TwistedRBHom R L V ρ Φ T T') (u : V) :
    f.fst (T u) = T' (f.snd u) :=
  LinearMap.congr_fun f.comm_op' u

/-- Representation equivariance `ψ (ρ(x, y) u) = ρ(φ x, φ y) (ψ u)` (``). -/
@[simp, grind =] theorem map_act {T T' : V →ₗ[R] L} (f : TwistedRBHom R L V ρ Φ T T')
    (x y : L) (u : V) :
    f.snd (ρ.act x y u) = ρ.act (f.fst x) (f.fst y) (f.snd u) :=
  f.map_act' x y u

/-- Cocycle equivariance `ψ (Φ ![x, y, z]) = Φ ![φ x, φ y, φ z]` (``). -/
@[simp, grind =] theorem map_cocycle {T T' : V →ₗ[R] L} (f : TwistedRBHom R L V ρ Φ T T')
    (x y z : L) :
    f.snd (Φ ![x, y, z]) = Φ ![f.fst x, f.fst y, f.fst z] := by
  have hv := AlternatingMap.congr_fun f.map_cocycle' ![x, y, z]
  change f.snd (Φ ![x, y, z]) = Φ (fun i ↦ f.fst (![x, y, z] i)) at hv
  have hcomp : (fun i ↦ f.fst (![x, y, z] i)) = ![f.fst x, f.fst y, f.fst z] := by
    ext i; fin_cases i <;> rfl
  rwa [hcomp] at hv

/-- Every bundled `TwistedRBHom` satisfies `IsTwistedRBHom`. -/
theorem isTwistedRBHom {T T' : V →ₗ[R] L} (f : TwistedRBHom R L V ρ Φ T T') :
    IsTwistedRBHom R L V ρ Φ T T' f.fst f.snd :=
  ⟨f.comm_op', f.map_act', f.map_cocycle'⟩

/-- Construct a bundled `TwistedRBHom` from `IsTwistedRBHom`. -/
def ofIsTwistedRBHom {T T' : V →ₗ[R] L} (φ : ThreeLie.Hom R L L) (ψ : V →ₗ[R] V)
    (h : IsTwistedRBHom R L V ρ Φ T T' φ ψ) : TwistedRBHom R L V ρ Φ T T' :=
  ⟨φ, ψ, h.1, h.2.1, h.2.2⟩

variable (R L V ρ Φ) in
/-- Identity homomorphism `(Id_L, Id_V)` of a `Φ`-twisted Rota-Baxter operator `T`. -/
def id (T : V →ₗ[R] L) : TwistedRBHom R L V ρ Φ T T where
  fst := ThreeLie.Hom.id
  snd := LinearMap.id
  comm_op' := by simp
  map_act' _ _ _ := by simp [ThreeLie.Hom.id_apply]
  map_cocycle' := by ext v; simp

/-- Composition of homomorphisms of `Φ`-twisted Rota-Baxter operators. -/
def comp {T₁ T₂ T₃ : V →ₗ[R] L} (g : TwistedRBHom R L V ρ Φ T₂ T₃)
    (f : TwistedRBHom R L V ρ Φ T₁ T₂) : TwistedRBHom R L V ρ Φ T₁ T₃ where
  fst := g.fst.comp f.fst
  snd := g.snd.comp f.snd
  comm_op' := by ext u; simp
  map_act' x y u := by simp
  map_cocycle' := by
    refine (isTwistedRBHom_iff ρ Φ T₁ T₃ (g.fst.comp f.fst) (g.snd.comp f.snd)).mpr
      ⟨fun u ↦ by simp, fun x y u ↦ by simp, fun x y z ↦ by simp⟩ |>.2.2

/-- Any homomorphism `(φ, ψ)` from `T` to `T'` induces a 3-Lie algebra homomorphism `ψ` between the
induced 3-Lie algebras `(V, [·, ·, ·]_T) → (V, [·, ·, ·]_{T'})`. -/
def toInducedHom {T T' : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T')]
    (f : TwistedRBHom R L V ρ Φ T T') :
    ThreeLie.Hom R (InducedThreeLie R L V ρ Φ T) (InducedThreeLie R L V ρ Φ T') where
  toLinearMap :=
    InducedThreeLie.toModule.symm.toLinearMap.comp
      (f.snd.comp InducedThreeLie.toModule.toLinearMap)
  map_bracket' x y z := InducedThreeLie.ext <| by
    simp [InducedThreeLie.bracket_val, map_add, f.map_act, f.map_cocycle, f.comm_op]

end TwistedRBHom

variable (R L V) in
/-- Bundled isomorphism `(φ, ψ)` of `Φ`-twisted Rota-Baxter operators from `T` to `T'`, where `φ` is
a 3-Lie algebra equivalence and `ψ` is an `R`-linear equivalence (`main.tex`, Definition L743–744).
-/
structure TwistedRBIso (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T T' : V →ₗ[R] L) where
  /-- Underlying 3-Lie algebra automorphism `φ : L ≃ L`. -/
  fst : ThreeLie.Equiv R L L
  /-- Underlying `R`-linear automorphism `ψ : V ≃ₗ[R] V`. -/
  snd : V ≃ₗ[R] V
  /-- Compatibility conditions ``. -/
  isHom : IsTwistedRBHom R L V ρ Φ T T' fst.toHom snd.toLinearMap

/-- Convert a `TwistedRBIso` to its underlying `TwistedRBHom`. -/
def TwistedRBIso.toHom {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T T' : V →ₗ[R] L}
    (e : TwistedRBIso R L V ρ Φ T T') : TwistedRBHom R L V ρ Φ T T' :=
  TwistedRBHom.ofIsTwistedRBHom e.fst.toHom e.snd.toLinearMap e.isHom

/-- Inverse of an isomorphism of `Φ`-twisted Rota-Baxter operators. -/
def TwistedRBIso.symm {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T T' : V →ₗ[R] L}
    (e : TwistedRBIso R L V ρ Φ T T') : TwistedRBIso R L V ρ Φ T' T where
  fst := e.fst.symm
  snd := e.snd.symm
  isHom := by
    obtain ⟨hc, ha, hΦ⟩ := (isTwistedRBHom_iff ρ Φ T T' e.fst.toHom e.snd.toLinearMap).mp e.isHom
    refine (isTwistedRBHom_iff ρ Φ T' T e.fst.symm.toHom e.snd.symm.toLinearMap).mpr
      ⟨fun u ↦ ?_, fun x y u ↦ ?_, fun x y z ↦ ?_⟩
    · rw [ThreeLie.Equiv.toHom_apply, LinearEquiv.coe_coe]
      apply (EquivLike.bijective e.fst).1
      rw [ThreeLie.Equiv.apply_symm_apply, ← ThreeLie.Equiv.toHom_apply, hc (e.snd.symm u),
        LinearEquiv.coe_coe, e.snd.apply_symm_apply]
    · simp only [ThreeLie.Equiv.toHom_apply, LinearEquiv.coe_coe]
      apply e.snd.injective
      have h := ha (e.fst.symm x) (e.fst.symm y) (e.snd.symm u)
      simp only [ThreeLie.Equiv.toHom_apply, LinearEquiv.coe_coe,
        ThreeLie.Equiv.apply_symm_apply, e.snd.apply_symm_apply] at h
      rw [e.snd.apply_symm_apply, h]
    · simp only [ThreeLie.Equiv.toHom_apply, LinearEquiv.coe_coe]
      apply e.snd.injective
      have h := hΦ (e.fst.symm x) (e.fst.symm y) (e.fst.symm z)
      simp only [ThreeLie.Equiv.toHom_apply, LinearEquiv.coe_coe,
        ThreeLie.Equiv.apply_symm_apply] at h
      rw [e.snd.apply_symm_apply, h]

end Morphisms

end Papers.arxiv_2107_13950
