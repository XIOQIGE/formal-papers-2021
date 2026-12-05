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

public import Papers.arxiv_2107_13950.TwistedRotaBaxter
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Cohomology of `Φ`-Twisted Rota-Baxter Operators on 3-Lie Algebras (§2.2)

This module formalizes Section 2.2 (`main.tex` L569–730) of Shuai Hou and Yunhe Sheng,
*Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras* (`arXiv:2107.13950`),
under standard Lean axioms:

1. **Induced representation `(L; ϱ)` of `(V, [·, ·, ·]_T)`** (`inducedRepEnd`, `inducedRep`,
   Lemma ``, `main.tex` L572–633).
2. **Induced coboundary operator `d_T`** (`dT`, `dT_apply_ιMulti`, `dT_zero_eq_zero_iff`,
   `main.tex` L635–654), including the explicit 1-cocycle characterization.
3. **The degree-zero coboundary map `δ : ⋀[R]^2 L →ₗ[R] (V →ₗ[R] L)`** (`deltaMap`,
   `deltaCochain`, `dT_zero_deltaCochain`, `dT_zero_comp_deltaCochain`, Proposition L659–702).
4. **Cohomology complex and cohomology modules `H^n_T(V; L)`** (`TwistedRBCochain`,
   `twistedRBDiff`, `twistedRBCocycles`, `twistedRBCoboundaries`, `TwistedRBCohomology`,
   `twistedRBComplex`, `twistedRBCohomologyEquivModuleCatHomology`, Definition L728–730, indexed by
   `k : ℕ` corresponding to paper degree `n = k + 1`), together with the degree-`1` (`H^2_T(V; L)`)
   cocycle and coboundary bridge (`linearMapToTwistedRBCochain1`,
   `linearMapToTwistedRBCochain1_mem_cocycles_iff`,
   `linearMapToTwistedRBCochain1_sub_mem_coboundaries_iff`, `mkTwistedRBCohomology_one_eq_iff`).

## Main declarations

- `Papers.arxiv_2107_13950.inducedRepEnd`, `Papers.arxiv_2107_13950.inducedRep`
- `Papers.arxiv_2107_13950.dT`, `Papers.arxiv_2107_13950.dT_apply_ιMulti`,
  `Papers.arxiv_2107_13950.dT_zero_eq_zero_iff`
- `Papers.arxiv_2107_13950.deltaMap`, `Papers.arxiv_2107_13950.deltaCochain`,
  `Papers.arxiv_2107_13950.dT_zero_deltaCochain`
- `Papers.arxiv_2107_13950.TwistedRBCochain`, `Papers.arxiv_2107_13950.twistedRBDiff`,
  `Papers.arxiv_2107_13950.twistedRBCocycles`,
  `Papers.arxiv_2107_13950.twistedRBCoboundaries`,
  `Papers.arxiv_2107_13950.TwistedRBCohomology`,
  `Papers.arxiv_2107_13950.twistedRBComplex`,
  `Papers.arxiv_2107_13950.twistedRBCohomologyEquivModuleCatHomology`
- `Papers.arxiv_2107_13950.linearMapToTwistedRBCochain1`,
  `Papers.arxiv_2107_13950.linearMapToTwistedRBCochain1_mem_cocycles_iff`,
  `Papers.arxiv_2107_13950.linearMapToTwistedRBCochain1_sub_mem_coboundaries_iff`,
  `Papers.arxiv_2107_13950.mkTwistedRBCohomology_one_eq_iff`

## Source correspondence

- `main.tex` (§2.2 L569–730):
  - Lemma L572 (``) — `inducedRepEnd`,
    `inducedRep`, `inducedRep_act_apply`
  - Coboundary `d_T` and closedness criterion L635–654 — `dT`, `dT_apply_ιMulti`,
    `dT_zero_eq_zero_iff`
  - Operator `δ` and Proposition L659–702 — `deltaMap`, `deltaCochain`, `dT_zero_deltaCochain`,
    `dT_zero_comp_deltaCochain`, `deltaCochain_mem_cocycles`
  - Cochain complex `(⊕_{n=1}^∞ C^n_T(V; 𝔤), ∂)` and Definition L728–730 — `TwistedRBCochain`,
    `twistedRBDiff`, `twistedRBDiff_comp_twistedRBDiff`, `twistedRBCocycles`,
    `twistedRBCoboundaries`, `TwistedRBCohomology`, `twistedRBComplex`,
    `twistedRBCohomologyEquivModuleCatHomology`, `linearMapToTwistedRBCochain1_mem_cocycles_iff`,
    `linearMapToTwistedRBCochain1_sub_mem_coboundaries_iff`, `mkTwistedRBCohomology_one_eq_iff`

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2107_13950

open scoped ThreeLie
open CategoryTheory

private lemma update_cons3_two {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by ext i; fin_cases i <;> rfl

private lemma exterior2_ext {R : Type u} {M : Type*} {N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^2 M →ₗ[R] N}
    (h : ∀ x y : M, f (exteriorPower.ιMulti R 2 ![x, y]) =
      g (exteriorPower.ιMulti R 2 ![x, y])) : f = g := by
  apply exteriorPower.linearMap_ext
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hv]
  exact h (v 0) (v 1)

/-! ### Induced Representation on `L` (L572–633) -/

section InducedRepresentation

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Action endomorphism `ϱ(u, v) : L →ₗ[R] L` sending `x ∈ L` to
`⦃T u, T v, x⦄ - T (ρ(x, T u)v + ρ(T v, x)u + Φ(T u, T v, x))`. -/
def inducedRepEnd (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (u v : V) : Module.End R L where
  toFun x := ⦃T u, T v, x⦄ - T (ρ.act x (T u) v + ρ.act (T v) x u + Φ ![T u, T v, x])
  map_add' x y := by
    have hΦ := Φ.map_update_add ![T u, T v, x] 2 x y
    rw [update_cons3_two, update_cons3_two, update_cons3_two] at hΦ
    simp only [ThreeLie.Ring.bracket_add_right, ρ.act_add_left, ρ.act_add_right,
      LinearMap.add_apply, hΦ, map_add]
    abel
  map_smul' r x := by
    have hΦ := Φ.map_update_smul ![T u, T v, x] 2 r x
    rw [update_cons3_two, update_cons3_two] at hΦ
    simp only [ThreeLie.Algebra.bracket_smul_right, ρ.act_smul_left, ρ.act_smul_right,
      LinearMap.smul_apply, hΦ, RingHom.id_apply, map_add, map_smul, smul_add, smul_sub]

/-- Pointwise formula for `inducedRepEnd`. -/
@[simp, grind =] theorem inducedRepEnd_apply (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (u v : V) (x : L) :
    inducedRepEnd R L V ρ Φ T u v x =
      ⦃T u, T v, x⦄ - T (ρ.act x (T u) v + ρ.act (T v) x u + Φ ![T u, T v, x]) := by rfl

/-- Projection `(x, u) ↦ x - T u` from `L ⋉_Φ V` to `L` vanishing on `Gr(T)`. -/
private def semidirectProj (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) :
    ThreeLie.TwistedSemidirect R L V ρ Φ →ₗ[R] L where
  toFun p := p.fst - T p.snd
  map_add' p q := by
    simp only [ThreeLie.TwistedSemidirect.add_fst, ThreeLie.TwistedSemidirect.add_snd, map_add]
    abel
  map_smul' r p := by
    simp [ThreeLie.TwistedSemidirect.smul_fst, ThreeLie.TwistedSemidirect.smul_snd, smul_sub]

private def graphLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (u : V) : ThreeLie.TwistedSemidirect R L V ρ Φ :=
  ⟨T u, u⟩

private def inlLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (x : L) :
    ThreeLie.TwistedSemidirect R L V ρ Φ :=
  ⟨x, 0⟩

private lemma graphLift_add (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (u v : V) :
    graphLift ρ Φ T (u + v) = graphLift ρ Φ T u + graphLift ρ Φ T v := by
  ext <;> simp [graphLift]

private lemma graphLift_smul (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (r : R) (u : V) :
    graphLift ρ Φ T (r • u) = r • graphLift ρ Φ T u := by
  ext <;> simp [graphLift]

private lemma semidirectProj_graphLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (u : V) :
    semidirectProj ρ Φ T (graphLift ρ Φ T u) = 0 :=
  sub_self (T u)

private lemma semidirectProj_inlLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (x : L) :
    semidirectProj ρ Φ T (inlLift ρ Φ x) = x := by
  simp [semidirectProj, inlLift]

private lemma eq_inlLift_add_graphLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (p : ThreeLie.TwistedSemidirect R L V ρ Φ) :
    p = inlLift ρ Φ (semidirectProj ρ Φ T p) + graphLift ρ Φ T p.snd := by
  ext
  · exact (sub_add_cancel p.fst (T p.snd)).symm
  · exact (zero_add p.snd).symm

private lemma bracket_graphLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (u v w : V) :
    ⦃graphLift ρ Φ T u, graphLift ρ Φ T v, graphLift ρ Φ T w⦄ =
      graphLift ρ Φ T (inducedBracket R L V ρ Φ T u v w) :=
  ThreeLie.TwistedSemidirect.ext (hT.out.map_inducedBracket u v w).symm
    (inducedBracket_def ρ Φ T u v w).symm

private lemma semidirectProj_bracket_inlLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (u v : V) (x : L) :
    semidirectProj ρ Φ T ⦃graphLift ρ Φ T u, graphLift ρ Φ T v, inlLift ρ Φ x⦄ =
      inducedRepEnd R L V ρ Φ T u v x := by
  simp only [semidirectProj, graphLift, inlLift, LinearMap.coe_mk, AddHom.coe_mk,
    ThreeLie.TwistedSemidirect.bracket_fst, ThreeLie.TwistedSemidirect.bracket_snd, map_zero,
    zero_add, inducedRepEnd_apply]
  rw [add_comm (ρ.act (T v) x u) (ρ.act x (T u) v)]

private lemma semidirectProj_bracket_graphLift (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (u v : V)
    (p : ThreeLie.TwistedSemidirect R L V ρ Φ) :
    semidirectProj ρ Φ T ⦃graphLift ρ Φ T u, graphLift ρ Φ T v, p⦄ =
      inducedRepEnd R L V ρ Φ T u v (semidirectProj ρ Φ T p) := by
  conv_lhs => rw [eq_inlLift_add_graphLift ρ Φ T p]
  rw [ThreeLie.Ring.bracket_add_right, map_add, semidirectProj_bracket_inlLift,
    bracket_graphLift, semidirectProj_graphLift, add_zero]

private lemma inducedRepEnd_add_left (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (u₁ u₂ v : V) :
    inducedRepEnd R L V ρ Φ T (u₁ + u₂) v =
      inducedRepEnd R L V ρ Φ T u₁ v + inducedRepEnd R L V ρ Φ T u₂ v := by
  ext x
  simp only [LinearMap.add_apply, ← semidirectProj_bracket_inlLift, graphLift_add,
    ThreeLie.Ring.add_bracket, map_add]

private lemma inducedRepEnd_add_right (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (u v₁ v₂ : V) :
    inducedRepEnd R L V ρ Φ T u (v₁ + v₂) =
      inducedRepEnd R L V ρ Φ T u v₁ + inducedRepEnd R L V ρ Φ T u v₂ := by
  ext x
  simp only [LinearMap.add_apply, ← semidirectProj_bracket_inlLift, graphLift_add,
    ThreeLie.Ring.bracket_add_mid, map_add]

private lemma inducedRepEnd_smul_left (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (r : R) (u v : V) :
    inducedRepEnd R L V ρ Φ T (r • u) v = r • inducedRepEnd R L V ρ Φ T u v := by
  ext x
  simp only [LinearMap.smul_apply, ← semidirectProj_bracket_inlLift, graphLift_smul,
    ThreeLie.Algebra.smul_bracket_apply, map_smul]

private lemma inducedRepEnd_smul_right (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (r : R) (u v : V) :
    inducedRepEnd R L V ρ Φ T u (r • v) = r • inducedRepEnd R L V ρ Φ T u v := by
  ext x
  simp only [LinearMap.smul_apply, ← semidirectProj_bracket_inlLift, graphLift_smul,
    ThreeLie.Algebra.bracket_smul_mid, map_smul]

private lemma inducedRepEnd_self (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] (u : V) :
    inducedRepEnd R L V ρ Φ T u u = 0 := by
  ext x
  rw [LinearMap.zero_apply, ← semidirectProj_bracket_inlLift, ThreeLie.Ring.bracket_self_left,
    map_zero]

/-- Alternating bilinear action `(u, v) ↦ ϱ(u, v)` on `InducedThreeLie R L V ρ Φ T`. -/
private def inducedRepAlt (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] :
    InducedThreeLie R L V ρ Φ T [⋀^Fin 2]→ₗ[R] Module.End R L where
  toFun p := inducedRepEnd R L V ρ Φ T (p 0).val (p 1).val
  map_update_add' := by
    intro dec p i a b
    have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec
    fin_cases i
    · exact inducedRepEnd_add_left ρ Φ T a.val b.val (p 1).val
    · exact inducedRepEnd_add_right ρ Φ T (p 0).val a.val b.val
  map_update_smul' := by
    intro dec p i r a
    have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst hdec
    fin_cases i
    · exact inducedRepEnd_smul_left ρ Φ T r a.val (p 1).val
    · exact inducedRepEnd_smul_right ρ Φ T r (p 0).val a.val
  map_eq_zero_of_eq' p i j h hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h01 : (p 0).val = (p 1).val := congrArg InducedThreeLie.val h
      change inducedRepEnd R L V ρ Φ T (p 0).val (p 1).val = 0
      rw [h01]
      exact inducedRepEnd_self ρ Φ T (p 1).val
    · have h10 : (p 1).val = (p 0).val := congrArg InducedThreeLie.val h
      change inducedRepEnd R L V ρ Φ T (p 0).val (p 1).val = 0
      rw [← h10]
      exact inducedRepEnd_self ρ Φ T (p 1).val
    · exact absurd rfl hij

variable (R L V) in
/-- A `Φ`-twisted Rota-Baxter operator `T : V →ₗ[R] L` induces a Kasymov representation `(L; ϱ)` of
the induced 3-Lie algebra `(V, [·, ·, ·]_T)` on `L`. -/
def inducedRep (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ThreeLie.Rep R (InducedThreeLie R L V ρ Φ T) L where
  toAlt := inducedRepAlt ρ Φ T
  lie_act' u₁ u₂ u₃ u₄ := LinearMap.ext fun x ↦ by
    change inducedRepEnd R L V ρ Φ T u₁.val u₂.val (inducedRepEnd R L V ρ Φ T u₃.val u₄.val x) -
        inducedRepEnd R L V ρ Φ T u₃.val u₄.val (inducedRepEnd R L V ρ Φ T u₁.val u₂.val x) =
      inducedRepEnd R L V ρ Φ T ⦃u₁, u₂, u₃⦄.val u₄.val x +
        inducedRepEnd R L V ρ Φ T u₃.val ⦃u₁, u₂, u₄⦄.val x
    have hadj := congrArg (semidirectProj ρ Φ T)
      ((ThreeLie.Rep.adjoint R (ThreeLie.TwistedSemidirect R L V ρ Φ)).act_act_sub
        (graphLift ρ Φ T u₁.val) (graphLift ρ Φ T u₂.val)
        (graphLift ρ Φ T u₃.val) (graphLift ρ Φ T u₄.val) (inlLift ρ Φ x))
    simp only [ThreeLie.Rep.adjoint_act_apply, map_sub, map_add, bracket_graphLift,
      semidirectProj_bracket_graphLift, semidirectProj_inlLift] at hadj
    exact hadj
  act_bracket' u₁ u₂ u₃ u₄ := LinearMap.ext fun x ↦ by
    change inducedRepEnd R L V ρ Φ T ⦃u₁, u₂, u₃⦄.val u₄.val x =
      inducedRepEnd R L V ρ Φ T u₁.val u₂.val (inducedRepEnd R L V ρ Φ T u₃.val u₄.val x) +
        inducedRepEnd R L V ρ Φ T u₂.val u₃.val (inducedRepEnd R L V ρ Φ T u₁.val u₄.val x) +
        inducedRepEnd R L V ρ Φ T u₃.val u₁.val (inducedRepEnd R L V ρ Φ T u₂.val u₄.val x)
    have hadj := congrArg (semidirectProj ρ Φ T)
      ((ThreeLie.Rep.adjoint R (ThreeLie.TwistedSemidirect R L V ρ Φ)).act_bracket_apply
        (graphLift ρ Φ T u₁.val) (graphLift ρ Φ T u₂.val)
        (graphLift ρ Φ T u₃.val) (graphLift ρ Φ T u₄.val) (inlLift ρ Φ x))
    simp only [ThreeLie.Rep.adjoint_act_apply, map_add, bracket_graphLift,
      semidirectProj_bracket_graphLift, semidirectProj_inlLift] at hadj
    exact hadj

/-- Action of `inducedRep R L V ρ Φ T` as the endomorphism `inducedRepEnd`. -/
theorem inducedRep_act {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (u v : InducedThreeLie R L V ρ Φ T) :
    (inducedRep R L V ρ Φ T).act u v = inducedRepEnd R L V ρ Φ T u.val v.val := by
  rw [ThreeLie.Rep.act_def]
  rfl

/-- Pointwise action formula for `inducedRep`. -/
@[simp, grind =] theorem inducedRep_act_apply {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (u v : InducedThreeLie R L V ρ Φ T) (x : L) :
    (inducedRep R L V ρ Φ T).act u v x =
      ⦃T u.val, T v.val, x⦄ -
        T (ρ.act x (T u.val) v.val + ρ.act (T v.val) x u.val + Φ ![T u.val, T v.val, x]) := by
  rw [inducedRep_act, inducedRepEnd_apply]

end InducedRepresentation

/-! ### Induced Coboundary Operator `d_T` and Closedness of 1-Cochains (L635–654) -/

section InducedCoboundary

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Coboundary operator `d_T : C^{k+1}_{3Lie}(V; L) →ₗ[R] C^{k+2}_{3Lie}(V; L)` of the induced
3-Lie algebra `(V, [·, ·, ·]_T)` with coefficients in `(L; ϱ)`. -/
noncomputable abbrev dT (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (k : ℕ) :
    ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L k →ₗ[R]
      ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L (k + 1) :=
  ThreeLie.Cochain.d R (InducedThreeLie R L V ρ Φ T) L (inducedRep R L V ρ Φ T) k

/-- All-degree Takhtajan–Daletskii evaluation formula for `d_T` on elementary 2-wedges. -/
theorem dT_apply_ιMulti {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (k : ℕ) (f : ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L k)
    (u v : Fin (k + 1) → InducedThreeLie R L V ρ Φ T) (w : InducedThreeLie R L V ρ Φ T) :
    dT R L V ρ Φ T k f (fun i ↦ exteriorPower.ιMulti R 2 ![u i, v i]) w =
      (∑ i : Fin k, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          f (Function.update (i.castSucc.removeNth fun l ↦ exteriorPower.ιMulti R 2 ![u l, v l]) j
            (exteriorPower.ιMulti R 2 ![⦃u i.castSucc, v i.castSucc, u j.succ⦄, v j.succ] +
              exteriorPower.ιMulti R 2 ![u j.succ, ⦃u i.castSucc, v i.castSucc, v j.succ⦄])) w) +
      (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i.val + 1) •
        f (i.removeNth fun l ↦ exteriorPower.ιMulti R 2 ![u l, v l]) ⦃u i, v i, w⦄) +
      (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        inducedRepEnd R L V ρ Φ T (u i).val (v i).val
          (f (i.removeNth fun l ↦ exteriorPower.ιMulti R 2 ![u l, v l]) w)) +
      (-1 : ℤ) ^ (k + 2) •
        (inducedRepEnd R L V ρ Φ T (v (Fin.last k)).val w.val
            (f (Fin.init fun l ↦ exteriorPower.ιMulti R 2 ![u l, v l]) (u (Fin.last k))) +
          inducedRepEnd R L V ρ Φ T w.val (u (Fin.last k)).val
            (f (Fin.init fun l ↦ exteriorPower.ιMulti R 2 ![u l, v l]) (v (Fin.last k)))) := by
  simp only [dT, ThreeLie.Cochain.d_apply_ιMulti, inducedRep_act]

/-- Explicit characterization of closed 1-cochains `g : V →ₗ[R] L` under `d_T`. -/
theorem dT_zero_eq_zero_iff {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (g : V →ₗ[R] L) :
    dT R L V ρ Φ T 0
        ((ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).symm
          (g.comp InducedThreeLie.toModule.toLinearMap)) = 0 ↔
      ∀ u₁ u₂ u₃ : V,
        ⦃T u₁, T u₂, g u₃⦄ + ⦃g u₁, T u₂, T u₃⦄ + ⦃T u₁, g u₂, T u₃⦄ =
          T (ρ.act (g u₃) (T u₁) u₂ + ρ.act (T u₂) (g u₃) u₁ + Φ ![T u₁, T u₂, g u₃]) +
            T (ρ.act (g u₁) (T u₂) u₃ + ρ.act (T u₃) (g u₁) u₂ + Φ ![T u₂, T u₃, g u₁]) +
            T (ρ.act (g u₂) (T u₃) u₁ + ρ.act (T u₁) (g u₂) u₃ + Φ ![T u₃, T u₁, g u₂]) +
            g (ρ.act (T u₁) (T u₂) u₃ + ρ.act (T u₂) (T u₃) u₁ +
              ρ.act (T u₃) (T u₁) u₂ + Φ ![T u₁, T u₂, T u₃]) := by
  let φ : InducedThreeLie R L V ρ Φ T →ₗ[R] L := g.comp InducedThreeLie.toModule.toLinearMap
  let c : ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L 0 :=
    (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).symm φ
  have hext : dT R L V ρ Φ T 0 c = 0 ↔
      ∀ u₁ u₂ u₃ : V,
        dT R L V ρ Φ T 0 c ![exteriorPower.ιMulti R 2 ![⟨u₁⟩, ⟨u₂⟩]] ⟨u₃⟩ = 0 := by
    rw [← (ThreeLie.Cochain.oneEquiv R (InducedThreeLie R L V ρ Φ T) L).map_eq_zero_iff]
    constructor
    · intro h u₁ u₂ u₃
      have h1 := LinearMap.congr_fun
        (LinearMap.congr_fun h (exteriorPower.ιMulti R 2 ![⟨u₁⟩, ⟨u₂⟩])) ⟨u₃⟩
      simpa only [ThreeLie.Cochain.oneEquiv_apply, LinearMap.zero_apply] using h1
    · intro h
      refine exterior2_ext fun a₁ a₂ ↦ LinearMap.ext fun a₃ ↦ ?_
      simpa only [ThreeLie.Cochain.oneEquiv_apply, LinearMap.zero_apply] using
        h a₁.val a₂.val a₃.val
  rw [hext]
  refine forall₃_congr fun u₁ u₂ u₃ ↦ ?_
  rw [ThreeLie.Cochain.d_zero_symm_apply]
  simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, InducedThreeLie.toModule_apply,
    inducedRep_act_apply, InducedThreeLie.bracket_val]
  rw [← ThreeLie.Ring.bracket_cycle (g u₁) (T u₂) (T u₃),
    ThreeLie.Ring.bracket_cycle (T u₃) (T u₁) (g u₂)]
  have hab :
      (⦃T u₁, T u₂, g u₃⦄ -
          T (ρ.act (g u₃) (T u₁) u₂ + ρ.act (T u₂) (g u₃) u₁ + Φ ![T u₁, T u₂, g u₃])) +
        (⦃g u₁, T u₂, T u₃⦄ -
          T (ρ.act (g u₁) (T u₂) u₃ + ρ.act (T u₃) (g u₁) u₂ + Φ ![T u₂, T u₃, g u₁])) +
        (⦃T u₁, g u₂, T u₃⦄ -
          T (ρ.act (g u₂) (T u₃) u₁ + ρ.act (T u₁) (g u₂) u₃ + Φ ![T u₃, T u₁, g u₂])) -
        g (ρ.act (T u₁) (T u₂) u₃ + ρ.act (T u₂) (T u₃) u₁ +
          ρ.act (T u₃) (T u₁) u₂ + Φ ![T u₁, T u₂, T u₃]) =
      (⦃T u₁, T u₂, g u₃⦄ + ⦃g u₁, T u₂, T u₃⦄ + ⦃T u₁, g u₂, T u₃⦄) -
        (T (ρ.act (g u₃) (T u₁) u₂ + ρ.act (T u₂) (g u₃) u₁ + Φ ![T u₁, T u₂, g u₃]) +
          T (ρ.act (g u₁) (T u₂) u₃ + ρ.act (T u₃) (g u₁) u₂ + Φ ![T u₂, T u₃, g u₁]) +
          T (ρ.act (g u₂) (T u₃) u₁ + ρ.act (T u₁) (g u₂) u₃ + Φ ![T u₃, T u₁, g u₂]) +
          g (ρ.act (T u₁) (T u₂) u₃ + ρ.act (T u₂) (T u₃) u₁ +
            ρ.act (T u₃) (T u₁) u₂ + Φ ![T u₁, T u₂, T u₃])) := by abel
  rw [hab, sub_eq_zero]

end InducedCoboundary

/-! ### The Map `δ : ⋀[R]^2 L →ₗ[R] (V →ₗ[R] L)` and Closedness under `d_T` (L655–702) -/

section DeltaOperator

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Linear map `δ : ⋀[R]^2 L →ₗ[R] (V →ₗ[R] L)` given by
`δ(𝔛)v = T(ρ(𝔛)v) - [𝔛, T v]_L + T(Φ(𝔛, T v))`. -/
noncomputable def deltaMap (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) :
    ⋀[R]^2 L →ₗ[R] (V →ₗ[R] L) where
  toFun 𝔛 :=
    T.comp (ρ.wedgeAct 𝔛) -
      (ThreeLie.Derivation.adWedge R L 𝔛 : L →ₗ[R] L).comp T +
      T.comp ((ThreeLie.alt3ToWedgeLM R L V Φ 𝔛).comp T)
  map_add' 𝔛₁ 𝔛₂ := by
    ext v
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      ThreeLie.Derivation.toLinearMap_add]
    abel
  map_smul' r 𝔛 := by
    ext v
    simp only [map_smul, RingHom.id_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, ThreeLie.Derivation.toLinearMap_smul,
      smul_sub, smul_add]

/-- General wedge evaluation formula for `deltaMap`. -/
theorem deltaMap_apply (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    (𝔛 : ⋀[R]^2 L) (v : V) :
    deltaMap R L V ρ Φ T 𝔛 v =
      T (ρ.wedgeAct 𝔛 v) - ThreeLie.Derivation.adWedge R L 𝔛 (T v) +
        T (ThreeLie.alt3ToWedgeLM R L V Φ 𝔛 (T v)) := by rfl

/-- Evaluation of `deltaMap` on an elementary 2-wedge `x ∧ y`. -/
@[simp, grind =] theorem deltaMap_ιMulti (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (x y : L) (v : V) :
    deltaMap R L V ρ Φ T (exteriorPower.ιMulti R 2 ![x, y]) v =
      T (ρ.act x y v) - ⦃x, y, T v⦄ + T (Φ ![x, y, T v]) := by
  rw [deltaMap_apply]
  simp

private lemma semidirectProj_inlLift_bracket_graphLift (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    (x y : L) (v : V) :
    semidirectProj ρ Φ T ⦃inlLift ρ Φ x, inlLift ρ Φ y, graphLift ρ Φ T v⦄ =
      -deltaMap R L V ρ Φ T (exteriorPower.ιMulti R 2 ![x, y]) v := by
  simp only [semidirectProj, inlLift, graphLift, LinearMap.coe_mk, AddHom.coe_mk,
    ThreeLie.TwistedSemidirect.bracket_fst, ThreeLie.TwistedSemidirect.bracket_snd, map_zero,
    add_zero, deltaMap_ιMulti, map_add]
  abel

variable (R L V) in
/-- Degree-`0` 3-Lie cochain `δ(𝔛) ∈ C^1_{3Lie}(V; L)` associated to `𝔛 ∈ ⋀[R]^2 L`. -/
noncomputable def deltaCochain (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ⋀[R]^2 L →ₗ[R] ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L 0 where
  toFun 𝔛 :=
    (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).symm
      ((deltaMap R L V ρ Φ T 𝔛).comp InducedThreeLie.toModule.toLinearMap)
  map_add' 𝔛₁ 𝔛₂ := by
    rw [← map_add]
    congr 1
    ext u
    simp
  map_smul' r 𝔛 := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext u
    simp

/-- Unfolding `deltaCochain` via `ThreeLie.Cochain.zeroEquiv`. -/
theorem deltaCochain_apply (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (𝔛 : ⋀[R]^2 L) :
    deltaCochain R L V ρ Φ T 𝔛 =
      (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).symm
        ((deltaMap R L V ρ Φ T 𝔛).comp InducedThreeLie.toModule.toLinearMap) := by rfl

/-- Applying `zeroEquiv` to `deltaCochain` recovers `deltaMap` composed with `toModule`. -/
theorem zeroEquiv_deltaCochain (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (𝔛 : ⋀[R]^2 L) :
    ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L (deltaCochain R L V ρ Φ T 𝔛) =
      (deltaMap R L V ρ Φ T 𝔛).comp InducedThreeLie.toModule.toLinearMap := by
  rw [deltaCochain_apply]
  exact (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).apply_symm_apply _

/-- Operator composition identity `(d_T)^0 ∘ δ = 0`. -/
@[simp] theorem dT_zero_comp_deltaCochain (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    (dT R L V ρ Φ T 0).comp (deltaCochain R L V ρ Φ T) = 0 := by
  refine exterior2_ext fun x y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    ← (ThreeLie.Cochain.oneEquiv R (InducedThreeLie R L V ρ Φ T) L).map_eq_zero_iff]
  refine exterior2_ext fun u₁ u₂ ↦ LinearMap.ext fun u₃ ↦ ?_
  simp only [ThreeLie.Cochain.oneEquiv_apply, LinearMap.zero_apply, deltaCochain_apply,
    ThreeLie.Cochain.d_zero_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    InducedThreeLie.toModule_apply, inducedRep_act,
    InducedThreeLie.bracket_val_eq_inducedBracket]
  have hfi := congrArg (semidirectProj ρ Φ T)
    (ThreeLie.Ring.fundamental_identity (inlLift ρ Φ x) (inlLift ρ Φ y)
      (graphLift ρ Φ T u₁.val) (graphLift ρ Φ T u₂.val) (graphLift ρ Φ T u₃.val))
  rw [bracket_graphLift,
    ThreeLie.Ring.bracket_cycle
      ⦃inlLift ρ Φ x, inlLift ρ Φ y, graphLift ρ Φ T u₁.val⦄
      (graphLift ρ Φ T u₂.val) (graphLift ρ Φ T u₃.val),
    ThreeLie.Ring.bracket_cycle (graphLift ρ Φ T u₁.val)
      ⦃inlLift ρ Φ x, inlLift ρ Φ y, graphLift ρ Φ T u₂.val⦄ (graphLift ρ Φ T u₃.val),
    ThreeLie.Ring.bracket_cycle
      ⦃inlLift ρ Φ x, inlLift ρ Φ y, graphLift ρ Φ T u₂.val⦄
      (graphLift ρ Φ T u₃.val) (graphLift ρ Φ T u₁.val)] at hfi
  simp only [map_add, semidirectProj_bracket_graphLift, semidirectProj_inlLift_bracket_graphLift,
    map_neg] at hfi
  rw [sub_eq_add_neg, hfi]
  abel

/-- For every `𝔛 ∈ ⋀[R]^2 L`, the cochain `δ(𝔛)` is closed under `d_T`, i.e., `d_T(δ(𝔛)) = 0`. -/
@[simp] theorem dT_zero_deltaCochain (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (𝔛 : ⋀[R]^2 L) :
    dT R L V ρ Φ T 0 (deltaCochain R L V ρ Φ T 𝔛) = 0 :=
  LinearMap.congr_fun (dT_zero_comp_deltaCochain ρ Φ T) 𝔛

/-- For every `𝔛 ∈ ⋀[R]^2 L`, `δ(𝔛)` belongs to the submodule of 1-cocycles of `(V, [·, ·, ·]_T)`
with coefficients in `(L; ϱ)`. -/
theorem deltaCochain_mem_cocycles (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (𝔛 : ⋀[R]^2 L) :
    deltaCochain R L V ρ Φ T 𝔛 ∈
      ThreeLie.cocycles R (InducedThreeLie R L V ρ Φ T) L (inducedRep R L V ρ Φ T) 0 := by
  rw [ThreeLie.mem_cocycles_iff]
  exact dT_zero_deltaCochain ρ Φ T 𝔛

end DeltaOperator

/-! ### Cochain Complex and Cohomology of a `Φ`-Twisted Rota-Baxter Operator (L705–730) -/

section TwistedRBCohomology

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Cochain spaces `C^{k+1}_T(V; L)` for a `Φ`-twisted Rota-Baxter operator `T`, 0-indexed by
`k : ℕ`: `ULift.{w} (⋀[R]^2 L)` in degree `0` and
`ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L k` in degree `k + 1`. -/
@[expose] def TwistedRBCochain (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] : ℕ → Type (max u v w)
  | 0 => ULift.{w} (⋀[R]^2 L)
  | k + 1 => ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L k

variable (R L V) in
/-- Additive commutative group structure on `TwistedRBCochain R L V ρ Φ T k`. -/
noncomputable instance instAddCommGroupTwistedRBCochain
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    (k : ℕ) → AddCommGroup (TwistedRBCochain R L V ρ Φ T k)
  | 0 => inferInstanceAs (AddCommGroup (ULift.{w} (⋀[R]^2 L)))
  | k + 1 =>
      inferInstanceAs (AddCommGroup (ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L k))

variable (R L V) in
/-- `R`-module structure on `TwistedRBCochain R L V ρ Φ T k`. -/
noncomputable instance instModuleTwistedRBCochain
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    (k : ℕ) → Module R (TwistedRBCochain R L V ρ Φ T k)
  | 0 => inferInstanceAs (Module R (ULift.{w} (⋀[R]^2 L)))
  | k + 1 =>
      inferInstanceAs (Module R (ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L k))

variable (R L V) in
/-- Canonical `R`-linear identification `TwistedRBCochain R L V ρ Φ T 0 ≃ₗ[R] ⋀[R]^2 L`. -/
noncomputable def twistedRBCochainZeroEquiv (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    TwistedRBCochain R L V ρ Φ T 0 ≃ₗ[R] ⋀[R]^2 L :=
  ULift.moduleEquiv

@[simp, grind =] theorem twistedRBCochainZeroEquiv_apply {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (x : TwistedRBCochain R L V ρ Φ T 0) :
    twistedRBCochainZeroEquiv R L V ρ Φ T x = ULift.down x := by rfl

@[simp, grind =] theorem twistedRBCochainZeroEquiv_symm_apply {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (𝔛 : ⋀[R]^2 L) :
    (twistedRBCochainZeroEquiv R L V ρ Φ T).symm 𝔛 = ULift.up 𝔛 := by rfl

variable (R L V) in
/-- Differential `∂ : C^{k+1}_T(V; L) →ₗ[R] C^{k+2}_T(V; L)`: `δ` in degree `0` and `d_T` in
degrees `k + 1`. -/
noncomputable def twistedRBDiff (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    (k : ℕ) → TwistedRBCochain R L V ρ Φ T k →ₗ[R] TwistedRBCochain R L V ρ Φ T (k + 1)
  | 0 => (deltaCochain R L V ρ Φ T).comp (twistedRBCochainZeroEquiv R L V ρ Φ T).toLinearMap
  | k + 1 => dT R L V ρ Φ T k

/-- Degree-`0` formula for `twistedRBDiff`. -/
theorem twistedRBDiff_zero (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    twistedRBDiff R L V ρ Φ T 0 =
      (deltaCochain R L V ρ Φ T).comp (twistedRBCochainZeroEquiv R L V ρ Φ T).toLinearMap := by
  rfl

/-- Higher-degree formula `twistedRBDiff (k + 1) = dT k`. -/
theorem twistedRBDiff_succ (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    twistedRBDiff R L V ρ Φ T (k + 1) = dT R L V ρ Φ T k := by rfl

/-- Square-zero law `∂ ∘ ∂ = 0` making `(TwistedRBCochain, twistedRBDiff)` a cochain complex. -/
@[simp] theorem twistedRBDiff_comp_twistedRBDiff {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    (twistedRBDiff R L V ρ Φ T (k + 1)).comp (twistedRBDiff R L V ρ Φ T k) = 0 := by
  cases k with
  | zero =>
    exact LinearMap.ext fun x ↦
      dT_zero_deltaCochain ρ Φ T (twistedRBCochainZeroEquiv R L V ρ Φ T x)
  | succ k =>
    exact ThreeLie.Cochain.d_comp_d R (InducedThreeLie R L V ρ Φ T) L
      (inducedRep R L V ρ Φ T) k

/-- Pointwise square-zero law `∂(∂ c) = 0`. -/
@[simp] theorem twistedRBDiff_apply_twistedRBDiff {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ)
    (c : TwistedRBCochain R L V ρ Φ T k) :
    twistedRBDiff R L V ρ Φ T (k + 1) (twistedRBDiff R L V ρ Φ T k c) = 0 :=
  LinearMap.congr_fun (twistedRBDiff_comp_twistedRBDiff k) c

variable (R L V) in
/-- Submodule `Z^{k+1}_T(V; L) := ker ∂^k` of `(k + 1)`-cocycles of `T`. -/
@[expose] noncomputable def twistedRBCocycles (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    Submodule R (TwistedRBCochain R L V ρ Φ T k) :=
  LinearMap.ker (twistedRBDiff R L V ρ Φ T k)

/-- Definitional characterization of `twistedRBCocycles`. -/
theorem twistedRBCocycles_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L)
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    twistedRBCocycles R L V ρ Φ T k = LinearMap.ker (twistedRBDiff R L V ρ Φ T k) := by rfl

@[simp, grind =] theorem mem_twistedRBCocycles_iff {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] {k : ℕ}
    (c : TwistedRBCochain R L V ρ Φ T k) :
    c ∈ twistedRBCocycles R L V ρ Φ T k ↔ twistedRBDiff R L V ρ Φ T k c = 0 :=
  LinearMap.mem_ker

variable (R L V) in
/-- Submodule `B^{k+1}_T(V; L)` of `(k + 1)`-coboundaries of `T`: `⊥` in degree `0` and
`range ∂^k` in degree `k + 1`. -/
noncomputable def twistedRBCoboundaries (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    (k : ℕ) → Submodule R (TwistedRBCochain R L V ρ Φ T k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (twistedRBDiff R L V ρ Φ T k)

@[simp] theorem twistedRBCoboundaries_zero (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    twistedRBCoboundaries R L V ρ Φ T 0 = ⊥ := by rfl

@[simp] theorem twistedRBCoboundaries_succ (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    twistedRBCoboundaries R L V ρ Φ T (k + 1) =
      LinearMap.range (twistedRBDiff R L V ρ Φ T k) := by rfl

/-- Membership characterization for coboundaries in positive shifted degree `k + 1`. -/
theorem mem_twistedRBCoboundaries_succ_iff {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ)
    (c : TwistedRBCochain R L V ρ Φ T (k + 1)) :
    c ∈ twistedRBCoboundaries R L V ρ Φ T (k + 1) ↔
      ∃ b : TwistedRBCochain R L V ρ Φ T k, twistedRBDiff R L V ρ Φ T k b = c :=
  LinearMap.mem_range

/-- Every coboundary of `T` is a cocycle of `T`. -/
theorem twistedRBCoboundaries_le_cocycles (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    twistedRBCoboundaries R L V ρ Φ T k ≤ twistedRBCocycles R L V ρ Φ T k := by
  cases k with
  | zero => simp
  | succ k => exact LinearMap.range_le_ker_iff.mpr (twistedRBDiff_comp_twistedRBDiff k)

variable (R L V) in
/-- The `(k + 1)`-st cohomology `R`-module `H^{k+1}_T(V; L) := Z^{k+1}_T(V; L) ⧸ B^{k+1}_T(V; L)`
for the `Φ`-twisted Rota-Baxter operator `T`. -/
@[expose] def TwistedRBCohomology (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) : Type (max u v w) :=
  twistedRBCocycles R L V ρ Φ T k ⧸
    (twistedRBCoboundaries R L V ρ Φ T k).comap (twistedRBCocycles R L V ρ Φ T k).subtype

variable (R L V) in
/-- Additive commutative group structure on `TwistedRBCohomology R L V ρ Φ T k`. -/
noncomputable instance instAddCommGroupTwistedRBCohomology (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    AddCommGroup (TwistedRBCohomology R L V ρ Φ T k) :=
  Submodule.Quotient.addCommGroup _

variable (R L V) in
/-- `R`-module structure on `TwistedRBCohomology R L V ρ Φ T k`. -/
noncomputable instance instModuleTwistedRBCohomology (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    Module R (TwistedRBCohomology R L V ρ Φ T k) :=
  Submodule.Quotient.module _

variable (R L V) in
/-- Quotient projection sending a cocycle of `T` to its cohomology class in `H^{k+1}_T(V; L)`. -/
noncomputable def mkTwistedRBCohomology (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    twistedRBCocycles R L V ρ Φ T k →ₗ[R] TwistedRBCohomology R L V ρ Φ T k :=
  Submodule.mkQ
    ((twistedRBCoboundaries R L V ρ Φ T k).comap (twistedRBCocycles R L V ρ Φ T k).subtype)

/-- Definitional characterization of `mkTwistedRBCohomology`. -/
theorem mkTwistedRBCohomology_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    mkTwistedRBCohomology R L V ρ Φ T k =
      Submodule.mkQ
        ((twistedRBCoboundaries R L V ρ Φ T k).comap
          (twistedRBCocycles R L V ρ Φ T k).subtype) := by rfl

/-- Every cohomology class in `TwistedRBCohomology` is represented by a cocycle. -/
theorem mkTwistedRBCohomology_surjective (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    Function.Surjective (mkTwistedRBCohomology R L V ρ Φ T k) :=
  Submodule.mkQ_surjective _

@[simp, grind =] theorem mkTwistedRBCohomology_eq_zero_iff {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ)
    (z : twistedRBCocycles R L V ρ Φ T k) :
    mkTwistedRBCohomology R L V ρ Φ T k z = 0 ↔ z.1 ∈ twistedRBCoboundaries R L V ρ Φ T k :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cocycles of `T` define the same cohomology class if and only if their difference is a
coboundary. -/
theorem mkTwistedRBCohomology_eq_iff {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ)
    (z₁ z₂ : twistedRBCocycles R L V ρ Φ T k) :
    mkTwistedRBCohomology R L V ρ Φ T k z₁ = mkTwistedRBCohomology R L V ρ Φ T k z₂ ↔
      (z₁ - z₂).1 ∈ twistedRBCoboundaries R L V ρ Φ T k := by
  rw [← sub_eq_zero, ← map_sub, mkTwistedRBCohomology_eq_zero_iff]

variable (R L V) in
/-- Categorical cochain complex `(TwistedRBCochain, twistedRBDiff)` in `ModuleCat R`. -/
noncomputable def twistedRBComplex (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  CochainComplex.of
    (fun k ↦ ModuleCat.of R (TwistedRBCochain R L V ρ Φ T k))
    (fun k ↦ ModuleCat.ofHom (twistedRBDiff R L V ρ Φ T k))
    (fun k ↦ ModuleCat.hom_ext (twistedRBDiff_comp_twistedRBDiff k))

variable (R L V) in
/-- Canonical identification of the degree-`k` object of `twistedRBComplex` with
`TwistedRBCochain R L V ρ Φ T k`. -/
noncomputable def twistedRBComplexXIso (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    (twistedRBComplex R L V ρ Φ T).X k ≅ ModuleCat.of R (TwistedRBCochain R L V ρ Φ T k) := by
  unfold twistedRBComplex; exact Iso.refl _

variable (R L V) in
/-- Under `twistedRBComplexXIso`, the differential of `twistedRBComplex` is `twistedRBDiff`. -/
@[reassoc] theorem twistedRBComplex_d (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    (twistedRBComplex R L V ρ Φ T).d k (k + 1) ≫
        (twistedRBComplexXIso R L V ρ Φ T (k + 1)).hom =
      (twistedRBComplexXIso R L V ρ Φ T k).hom ≫
        ModuleCat.ofHom (twistedRBDiff R L V ρ Φ T k) := by
  dsimp +instances [twistedRBComplexXIso, twistedRBComplex]; simp

variable (R L V) in
/-- Canonical `R`-linear isomorphism between concrete `TwistedRBCohomology R L V ρ Φ T k` and the
categorical cohomology `(twistedRBComplex R L V ρ Φ T).homology k` in `ModuleCat R`. -/
noncomputable def twistedRBCohomologyEquivModuleCatHomology (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (k : ℕ) :
    TwistedRBCohomology R L V ρ Φ T k ≃ₗ[R] (twistedRBComplex R L V ρ Φ T).homology k := by
  have hZ : ∀ (n : ℕ) (z : TwistedRBCochain R L V ρ Φ T n),
      z ∈ twistedRBCocycles R L V ρ Φ T n ↔
        (twistedRBComplex R L V ρ Φ T).d n (n + 1)
          ((twistedRBComplexXIso R L V ρ Φ T n).inv z) = 0 := by
    intro n z
    rw [mem_twistedRBCocycles_iff,
      (twistedRBComplex R L V ρ Φ T).moduleCat_d_inv_eq_zero_iff
        (twistedRBDiff R L V ρ Φ T) (twistedRBComplex_d R L V ρ Φ T) z]
  have hB : ∀ (n : ℕ) (z : TwistedRBCochain R L V ρ Φ T n),
      z ∈ twistedRBCoboundaries R L V ρ Φ T n ↔
        ∃ y : (twistedRBComplex R L V ρ Φ T).X ((ComplexShape.up ℕ).prev n),
          (twistedRBComplex R L V ρ Φ T).d ((ComplexShape.up ℕ).prev n) n y =
            (twistedRBComplexXIso R L V ρ Φ T n).inv z :=
    (twistedRBComplex R L V ρ Φ T).moduleCat_mem_iff_exists_d_eq_inv
      (twistedRBCoboundaries R L V ρ Φ T) (twistedRBDiff R L V ρ Φ T)
      (twistedRBComplex_d R L V ρ Φ T) (twistedRBCoboundaries_zero ρ Φ T)
      (twistedRBCoboundaries_succ ρ Φ T)
  let π := (twistedRBComplex R L V ρ Φ T).moduleCatCohomologyClassOfIso
    (TwistedRBCochain R L V ρ Φ T) (twistedRBCocycles R L V ρ Φ T)
    (twistedRBComplexXIso R L V ρ Φ T) hZ k
  have hker :
      (twistedRBCoboundaries R L V ρ Φ T k).comap
          (twistedRBCocycles R L V ρ Φ T k).subtype = LinearMap.ker π := by
    ext z
    exact ((twistedRBComplex R L V ρ Φ T).moduleCatCohomologyClassOfIso_eq_zero_iff
      (TwistedRBCochain R L V ρ Φ T) (twistedRBCocycles R L V ρ Φ T)
      (twistedRBCoboundaries R L V ρ Φ T) (twistedRBComplexXIso R L V ρ Φ T) hZ hB k z).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (π.quotKerEquivOfSurjective
      ((twistedRBComplex R L V ρ Φ T).moduleCatCohomologyClassOfIso_surjective _ _ _ hZ k))

/-! ### Degree-`1` (`H^2_T(V; L)`) Bridge for Linear Maps `V →ₗ[R] L` -/

/-- Embed a linear map `g : V →ₗ[R] L` as a degree-`1` cochain in `TwistedRBCochain R L V ρ Φ T 1`.
-/
noncomputable def linearMapToTwistedRBCochain1 {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (g : V →ₗ[R] L) :
    TwistedRBCochain R L V ρ Φ T 1 :=
  (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).symm
    (g.comp InducedThreeLie.toModule.toLinearMap)

/-- Definitional characterization of `linearMapToTwistedRBCochain1`. -/
theorem linearMapToTwistedRBCochain1_def {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (g : V →ₗ[R] L) :
    linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) g =
      (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).symm
        (g.comp InducedThreeLie.toModule.toLinearMap) := by rfl

/-- Applying `zeroEquiv` to `linearMapToTwistedRBCochain1 g` recovers `g ∘ toModule`. -/
theorem zeroEquiv_linearMapToTwistedRBCochain1 {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (g : V →ₗ[R] L) :
    ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L
        (linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) g) =
      g.comp InducedThreeLie.toModule.toLinearMap := by
  rw [linearMapToTwistedRBCochain1_def]
  exact (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).apply_symm_apply _

/-- Pointwise characterization of when `linearMapToTwistedRBCochain1 g` lies in
`twistedRBCocycles R L V ρ Φ T 1`. -/
theorem linearMapToTwistedRBCochain1_mem_cocycles_iff {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (g : V →ₗ[R] L) :
    linearMapToTwistedRBCochain1 g ∈ twistedRBCocycles R L V ρ Φ T 1 ↔
      ∀ u₁ u₂ u₃ : V,
        ⦃T u₁, T u₂, g u₃⦄ + ⦃g u₁, T u₂, T u₃⦄ + ⦃T u₁, g u₂, T u₃⦄ =
          T (ρ.act (g u₃) (T u₁) u₂ + ρ.act (T u₂) (g u₃) u₁ + Φ ![T u₁, T u₂, g u₃]) +
            T (ρ.act (g u₁) (T u₂) u₃ + ρ.act (T u₃) (g u₁) u₂ + Φ ![T u₂, T u₃, g u₁]) +
            T (ρ.act (g u₂) (T u₃) u₁ + ρ.act (T u₁) (g u₂) u₃ + Φ ![T u₃, T u₁, g u₂]) +
            g (ρ.act (T u₁) (T u₂) u₃ + ρ.act (T u₂) (T u₃) u₁ +
              ρ.act (T u₃) (T u₁) u₂ + Φ ![T u₁, T u₂, T u₃]) := by
  rw [mem_twistedRBCocycles_iff]
  exact dT_zero_eq_zero_iff g

/-- Characterization of when the difference of two linear maps `g₁, g₂ : V →ₗ[R] L` is a
degree-`1` coboundary in `twistedRBCoboundaries R L V ρ Φ T 1`. -/
theorem linearMapToTwistedRBCochain1_sub_mem_coboundaries_iff {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (g₁ g₂ : V →ₗ[R] L) :
    linearMapToTwistedRBCochain1 g₁ - linearMapToTwistedRBCochain1 g₂ ∈
        twistedRBCoboundaries R L V ρ Φ T 1 ↔
      ∃ 𝔛 : ⋀[R]^2 L, ∀ u : V, g₁ u - g₂ u = deltaMap R L V ρ Φ T 𝔛 u := by
  rw [mem_twistedRBCoboundaries_succ_iff]
  let c₁ : ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L 0 :=
    linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) g₁
  let c₂ : ThreeLie.Cochain R (InducedThreeLie R L V ρ Φ T) L 0 :=
    linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) g₂
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨twistedRBCochainZeroEquiv R L V ρ Φ T b, fun u ↦ ?_⟩
    have hb' : deltaCochain R L V ρ Φ T (twistedRBCochainZeroEquiv R L V ρ Φ T b) = c₁ - c₂ := hb
    have h0 := congrArg (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L) hb'
    rw [zeroEquiv_deltaCochain, map_sub, zeroEquiv_linearMapToTwistedRBCochain1,
      zeroEquiv_linearMapToTwistedRBCochain1] at h0
    simpa using (LinearMap.congr_fun h0 ⟨u⟩).symm
  · rintro ⟨𝔛, h𝔛⟩
    refine ⟨(twistedRBCochainZeroEquiv R L V ρ Φ T).symm 𝔛, ?_⟩
    change deltaCochain R L V ρ Φ T
        (twistedRBCochainZeroEquiv R L V ρ Φ T
          ((twistedRBCochainZeroEquiv R L V ρ Φ T).symm 𝔛)) = c₁ - c₂
    apply (ThreeLie.Cochain.zeroEquiv R (InducedThreeLie R L V ρ Φ T) L).injective
    rw [(twistedRBCochainZeroEquiv R L V ρ Φ T).apply_symm_apply, zeroEquiv_deltaCochain, map_sub,
      zeroEquiv_linearMapToTwistedRBCochain1, zeroEquiv_linearMapToTwistedRBCochain1]
    ext u
    simpa using (h𝔛 u.val).symm

/-- Two cocycles `g₁, g₂ : V →ₗ[R] L` represent the same cohomology class in
`TwistedRBCohomology R L V ρ Φ T 1` if and only if `g₁ - g₂ = δ(𝔛)` for some `𝔛 ∈ ⋀[R]^2 L`. -/
theorem mkTwistedRBCohomology_one_eq_iff {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (g₁ g₂ : V →ₗ[R] L)
    (hg₁ : linearMapToTwistedRBCochain1 g₁ ∈ twistedRBCocycles R L V ρ Φ T 1)
    (hg₂ : linearMapToTwistedRBCochain1 g₂ ∈ twistedRBCocycles R L V ρ Φ T 1) :
    mkTwistedRBCohomology R L V ρ Φ T 1 ⟨linearMapToTwistedRBCochain1 g₁, hg₁⟩ =
        mkTwistedRBCohomology R L V ρ Φ T 1 ⟨linearMapToTwistedRBCochain1 g₂, hg₂⟩ ↔
      ∃ 𝔛 : ⋀[R]^2 L, ∀ u : V, g₁ u - g₂ u = deltaMap R L V ρ Φ T 𝔛 u := by
  rw [mkTwistedRBCohomology_eq_iff]
  exact linearMapToTwistedRBCochain1_sub_mem_coboundaries_iff g₁ g₂

end TwistedRBCohomology

end Papers.arxiv_2107_13950
