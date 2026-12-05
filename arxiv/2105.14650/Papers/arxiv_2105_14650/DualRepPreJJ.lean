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

public import Papers.arxiv_2105_14650.RepHomPreJacobiJordan
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Double Duals and Three-Way Characterization of Hom-Pre-Jacobi–Jordan Dual Representations

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines 832–850): double-dual evaluation and
repair of Proposition ``, the three-way equivalence characterizing when
`(dualTwistHomModule φ.symm.toLinearMap, dualAction H ρ φ.symm.toLinearMap,
dualAction H lam φ.symm.toLinearMap)` is a representation of `H`, a concrete counterexample on
`leftPreJJHomAlg`, and a nontrivial positive witness where all three equivalent conditions hold.

## Main declarations

- `dualAction_dualAction_eval`, `dualTwistHomModule_doubleDual_eval`,
  `dualAction_dualAction_evalEquiv`:
  evaluation of the iterated `dualAction` and double-dual `dualTwistHomModule` along
  `Module.Dual.eval R M` and `Module.evalEquiv R M`.
- `IsHomPreJJRepr.doubleDual_eval`, `IsHomPreJJRepr.doubleDual_evalEquiv`,
  `IsHomPreJJRepr.dual_of_dualRepr_eval`, `IsHomPreJJRepr.sum_neg_of_dualRepr_of_injective`:
  applying `IsHomPreJJRepr.dual` twice gives `(V**, ρ**, lam**, φ**)` restricting to `(ρ, lam)`
  along `Module.Dual.eval R M` (and recovering `(ρ, lam)` identically under
  `[Module.IsReflexive R M]`), whereas when `(V*, ρ*, lam*, (φ⁻¹)*)` is a representation, its
  dual restricts along `Module.Dual.eval R M` to `(ρ + lam, -lam, φ)`.
- `isHomPreJJRepr_sum_neg_iff`, `isHomPreJJRepr_dual_tfae`,
  `isHomPreJJRepr_sum_neg_iff_dualRepr`, `isHomPreJJRepr_dualRepr_iff`:
  three-way equivalence between `IsHomPreJJRepr H V (ρ + lam) (-lam)`,
  `IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap) (dualAction H ρ ...) ...`,
  and `∀ x y : A, lam (H.twist x) ∘ₗ lam y = lam (H.twist y) ∘ₗ lam x` (`main.tex`, lines
  838–850).
- `leftPreJJ_dualRepr_counterexample`, `leftPreJJ_dualRepr_tfae_witness`:
  concrete counterexample on `leftPreJJHomAlg` showing `(L*, R*, (α⁻¹)*)` need not be a
  representation, together with a nontrivial representation of `leftPreJJHomAlg` satisfying all
  three equivalent conditions with nonzero `ρ`, `lam`, `ρ + lam`, and `lam ∘ lam`.

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 832–850):
  - Lines 832–836 (``): double-dual evaluation and repair of Proposition
    ``.
  - Lines 837–850: three-way equivalence characterizing when `(V*, ρ*, λ*, (φ⁻¹)*)` is a
    representation.

## Formalization Notes

- Proposition `` (`main.tex`, lines 833–836) writes the dual carrier as `V` instead
  of `V*` (`Module.Dual R M`) and asserts unconditionally that the dual representation of
  `(V, ρ*, λ*, (φ⁻¹)*)` is `(V, ρ, λ, φ)`. First, `(V*, ρ*, λ*, (φ⁻¹)*)` need not be a
  representation at all (`leftPreJJ_dualRepr_counterexample` on `leftPreJJHomAlg`). Second,
  applying `IsHomPreJJRepr.dual` twice to `(V, ρ, λ, φ)` yields `(V**, ρ**, λ**, φ**)` restricting
  along `Module.Dual.eval R M` to `(V, ρ, λ, φ)` (`IsHomPreJJRepr.doubleDual_eval` and
  `IsHomPreJJRepr.doubleDual_evalEquiv`), whereas when `(V*, ρ*, λ*, (φ⁻¹)*)` is itself a
  representation, its dual restricts along `Module.Dual.eval R M` to `(V, ρ + λ, -λ, φ)`
  (`IsHomPreJJRepr.dual_of_dualRepr_eval`) rather than `(V, ρ, λ, φ)`.
- In the three-way equivalence (`main.tex`, lines 838–850), neither regularity of `H.twist` nor
  finite-dimensionality of `M` is needed over a field (`isHomPreJJRepr_dual_tfae`), and line 848
  prints $\mu(\alpha(x))\mu(y) = \mu(\alpha(y))\mu(x)$ where
  $\lambda(\alpha(x))\lambda(y) = \lambda(\alpha(y))\lambda(x)$ is meant.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Double-dual evaluation and Proposition `` -/

section DoubleDual

section TwistEval

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Evaluating the double-dual twist map `(dualTwistHomModule φ.toLinearMap.dualMap).twist` on
`Module.Dual.eval R M u` equals `Module.Dual.eval R M (φ u)`. -/
theorem dualTwistHomModule_doubleDual_eval (φ : M ≃ₗ[R] M) (u : M) :
    (dualTwistHomModule φ.toLinearMap.dualMap).twist (Module.Dual.eval R M u) =
      Module.Dual.eval R M (φ u) := by
  have hnat := DFunLike.congr_fun (Module.Dual.eval_naturality φ.toLinearMap) u
  simpa [dualTwistHomModule_def] using hnat

end TwistEval

section ActionEval

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Evaluating the iterated `dualAction` on `Module.Dual.eval R M u` recovers
`Module.Dual.eval R M (f x u)` whenever `φ` intertwines `f` with `H.twist`. -/
theorem dualAction_dualAction_eval (H : HomAlgebra R A)
    (f : A →ₗ[R] Module.End R M) (φ : M ≃ₗ[R] M)
    (hf : ∀ x : A, φ.toLinearMap ∘ₗ f x = f (H.twist x) ∘ₗ φ.toLinearMap)
    (x : A) (u : M) :
    dualAction H (dualAction H f φ.symm.toLinearMap) φ.toLinearMap.dualMap x
        (Module.Dual.eval R M u) =
      Module.Dual.eval R M (f x u) := by
  ext ξ
  have h1 := DFunLike.congr_fun (hf x) u
  have h2 := DFunLike.congr_fun (hf (H.twist x)) (φ u)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  simp only [dualAction_apply_apply, Module.Dual.eval_apply, LinearMap.dualMap_apply,
    LinearEquiv.coe_coe]
  rw [← h2, ← h1, φ.symm_apply_apply, φ.symm_apply_apply]

/-- For a reflexive module `M`, conjugating the iterated `dualAction` by `Module.evalEquiv R M`
recovers `f x` identically. -/
theorem dualAction_dualAction_evalEquiv [Module.IsReflexive R M] (H : HomAlgebra R A)
    (f : A →ₗ[R] Module.End R M) (φ : M ≃ₗ[R] M)
    (hf : ∀ x : A, φ.toLinearMap ∘ₗ f x = f (H.twist x) ∘ₗ φ.toLinearMap) (x : A) :
    (Module.evalEquiv R M).symm.toLinearMap ∘ₗ
        dualAction H (dualAction H f φ.symm.toLinearMap) φ.toLinearMap.dualMap x ∘ₗ
        (Module.evalEquiv R M).toLinearMap =
      f x := by
  ext u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.evalEquiv_apply]
  rw [dualAction_dualAction_eval H f φ hf x u, ← Module.evalEquiv_apply R M,
    (Module.evalEquiv R M).symm_apply_apply]

/-- Applying `IsHomPreJJRepr.dual` twice to `(V, ρ, lam)` yields a double-dual representation on
`dualTwistHomModule φ.toLinearMap.dualMap` that restricts along `Module.Dual.eval R M` to
`(V, ρ, lam)`. -/
theorem IsHomPreJJRepr.doubleDual_eval {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {φ : M ≃ₗ[R] M}
    (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H (dualTwistHomModule φ.toLinearMap.dualMap)
        (dualAction H (dualAction H ρ φ.symm.toLinearMap) φ.toLinearMap.dualMap)
        (dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap) ∧
      (∀ u : M,
        (dualTwistHomModule φ.toLinearMap.dualMap).twist (Module.Dual.eval R M u) =
          Module.Dual.eval R M (V.twist u)) ∧
      (∀ (x : A) (u : M),
        dualAction H (dualAction H ρ φ.symm.toLinearMap) φ.toLinearMap.dualMap x
            (Module.Dual.eval R M u) =
          Module.Dual.eval R M (ρ x u)) ∧
      ∀ (x : A) (u : M),
        dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap x
            (Module.Dual.eval R M u) =
          Module.Dual.eval R M (lam x u) := by
  have h1 := h.dual hV
  have h2 := h1.dual (φ := φ.symm.dualMap) rfl
  have hsymm : (φ.symm.dualMap).symm.toLinearMap = φ.toLinearMap.dualMap := rfl
  rw [hsymm, dualAction_add, dualAction_neg, add_neg_cancel_right, neg_neg] at h2
  have hρ_tw : ∀ x : A, φ.toLinearMap ∘ₗ ρ x = ρ (H.twist x) ∘ₗ φ.toLinearMap := fun x ↦ by
    simpa [hV] using h.comp_twist_left x
  have hlam_tw : ∀ x : A, φ.toLinearMap ∘ₗ lam x = lam (H.twist x) ∘ₗ φ.toLinearMap := fun x ↦ by
    simpa [hV] using h.comp_twist_right x
  refine ⟨h2, fun u ↦ ?_, fun x u ↦ dualAction_dualAction_eval H ρ φ hρ_tw x u,
    fun x u ↦ dualAction_dualAction_eval H lam φ hlam_tw x u⟩
  rw [dualTwistHomModule_doubleDual_eval, hV, LinearEquiv.coe_coe]

/-- When `M` is reflexive (`[Module.IsReflexive R M]`), pulling back the double-dual
representation from `IsHomPreJJRepr.doubleDual_eval` along `Module.evalEquiv R M` recovers
`(V.twist, ρ, lam)` identically. -/
theorem IsHomPreJJRepr.doubleDual_evalEquiv [Module.IsReflexive R M]
    {H : HomAlgebra R A} {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M}
    {φ : M ≃ₗ[R] M} (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H (dualTwistHomModule φ.toLinearMap.dualMap)
        (dualAction H (dualAction H ρ φ.symm.toLinearMap) φ.toLinearMap.dualMap)
        (dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap) ∧
      (Module.evalEquiv R M).symm.toLinearMap ∘ₗ
          (dualTwistHomModule φ.toLinearMap.dualMap).twist ∘ₗ
          (Module.evalEquiv R M).toLinearMap =
        V.twist ∧
      (∀ x : A,
        (Module.evalEquiv R M).symm.toLinearMap ∘ₗ
            dualAction H (dualAction H ρ φ.symm.toLinearMap) φ.toLinearMap.dualMap x ∘ₗ
            (Module.evalEquiv R M).toLinearMap =
          ρ x) ∧
      ∀ x : A,
        (Module.evalEquiv R M).symm.toLinearMap ∘ₗ
            dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap x ∘ₗ
            (Module.evalEquiv R M).toLinearMap =
          lam x := by
  obtain ⟨hdd, htw, hρ, hlam⟩ := h.doubleDual_eval hV
  refine ⟨hdd, LinearMap.ext fun u ↦ ?_, fun x ↦ LinearMap.ext fun u ↦ ?_,
    fun x ↦ LinearMap.ext fun u ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.evalEquiv_apply]
    rw [htw, ← Module.evalEquiv_apply R M, (Module.evalEquiv R M).symm_apply_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.evalEquiv_apply]
    rw [hρ, ← Module.evalEquiv_apply R M, (Module.evalEquiv R M).symm_apply_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.evalEquiv_apply]
    rw [hlam, ← Module.evalEquiv_apply R M, (Module.evalEquiv R M).symm_apply_apply]

/-- When `(dualTwistHomModule φ.symm.toLinearMap, dualAction H ρ φ.symm.toLinearMap,
dualAction H lam φ.symm.toLinearMap)` is itself a representation of `H`, applying
`IsHomPreJJRepr.dual` to it yields a representation on `dualTwistHomModule φ.toLinearMap.dualMap`
that restricts along `Module.Dual.eval R M` to `(ρ + lam, -lam, V.twist)` (repairing
Proposition `` at `main.tex`, lines 833–836). -/
theorem IsHomPreJJRepr.dual_of_dualRepr_eval {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} {φ : M ≃ₗ[R] M}
    (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam)
    (hd : IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
      (dualAction H ρ φ.symm.toLinearMap) (dualAction H lam φ.symm.toLinearMap)) :
    IsHomPreJJRepr H (dualTwistHomModule φ.toLinearMap.dualMap)
        (dualAction H (dualAction H ρ φ.symm.toLinearMap) φ.toLinearMap.dualMap +
          dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap)
        (-dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap) ∧
      (∀ u : M,
        (dualTwistHomModule φ.toLinearMap.dualMap).twist (Module.Dual.eval R M u) =
          Module.Dual.eval R M (V.twist u)) ∧
      (∀ (x : A) (u : M),
        (dualAction H (dualAction H ρ φ.symm.toLinearMap) φ.toLinearMap.dualMap +
            dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap) x
            (Module.Dual.eval R M u) =
          Module.Dual.eval R M ((ρ + lam) x u)) ∧
      ∀ (x : A) (u : M),
        (-dualAction H (dualAction H lam φ.symm.toLinearMap) φ.toLinearMap.dualMap) x
            (Module.Dual.eval R M u) =
          Module.Dual.eval R M ((-lam) x u) := by
  have hd2 := hd.dual (φ := φ.symm.dualMap) rfl
  have hsymm : (φ.symm.dualMap).symm.toLinearMap = φ.toLinearMap.dualMap := rfl
  rw [hsymm] at hd2
  have hρ_tw : ∀ x : A, φ.toLinearMap ∘ₗ ρ x = ρ (H.twist x) ∘ₗ φ.toLinearMap := fun x ↦ by
    simpa [hV] using h.comp_twist_left x
  have hlam_tw : ∀ x : A, φ.toLinearMap ∘ₗ lam x = lam (H.twist x) ∘ₗ φ.toLinearMap := fun x ↦ by
    simpa [hV] using h.comp_twist_right x
  refine ⟨hd2, fun u ↦ ?_, fun x u ↦ ?_, fun x u ↦ ?_⟩
  · rw [dualTwistHomModule_doubleDual_eval, hV, LinearEquiv.coe_coe]
  · simp only [LinearMap.add_apply, dualAction_dualAction_eval H ρ φ hρ_tw,
      dualAction_dualAction_eval H lam φ hlam_tw, map_add]
  · simp only [LinearMap.neg_apply, dualAction_dualAction_eval H lam φ hlam_tw, map_neg]

/-- If `Module.Dual.eval R M` is injective and `(dualTwistHomModule φ.symm.toLinearMap,
dualAction H ρ φ.symm.toLinearMap, dualAction H lam φ.symm.toLinearMap)` is a representation,
then `(V, ρ + lam, -lam)` is a representation of `H`. -/
theorem IsHomPreJJRepr.sum_neg_of_dualRepr_of_injective {H : HomAlgebra R A}
    {V : HomModule R M} {ρ lam : A →ₗ[R] Module.End R M} {φ : M ≃ₗ[R] M}
    (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam)
    (hd : IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
      (dualAction H ρ φ.symm.toLinearMap) (dualAction H lam φ.symm.toLinearMap))
    (hinj : Function.Injective (Module.Dual.eval R M)) :
    IsHomPreJJRepr H V (ρ + lam) (-lam) := by
  obtain ⟨hd2, htw, hsum, hneg⟩ := h.dual_of_dualRepr_eval hV hd
  refine isHomPreJJRepr_iff_pointwise.mpr ⟨fun x v ↦ ?_, fun x y v ↦ ?_,
      fun x v ↦ ?_, fun x y v ↦ ?_⟩
  · simpa using h.toSubAdjacent.comp_twist_apply x v
  · simpa using h.toSubAdjacent.map_mul_comp_apply x y v
  · simp only [LinearMap.neg_apply, map_neg, h.comp_twist_right_apply]
  · apply hinj
    have hcomp := hd2.mul_comp_twist_right_apply x y (Module.Dual.eval R M v)
    simp only [htw, hsum, hneg] at hcomp
    simp only [map_add, map_sub, map_neg]
    exact hcomp

end ActionEval

end DoubleDual

/-! ### 2. Three-way characterization of dual representations (`main.tex`, lines 838–850) -/

section ThreeWayEquivalence

section CommRingPart

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup M] [Module R A] [Module R M]

/-- Equivalence `(i) ↔ (iii)` (`main.tex`, lines 843–848) over any commutative ring `R`: for a
representation `(V, ρ, lam)` of `H`, `(V, ρ + lam, -lam)` is a representation of `H` if and only
if `lam (H.twist x) ∘ₗ lam y = lam (H.twist y) ∘ₗ lam x` for all `x, y : A`. -/
theorem isHomPreJJRepr_sum_neg_iff {H : HomAlgebra R A} {V : HomModule R M}
    {ρ lam : A →ₗ[R] Module.End R M} (h : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H V (ρ + lam) (-lam) ↔
      ∀ x y : A, lam (H.twist x) ∘ₗ lam y = lam (H.twist y) ∘ₗ lam x := by
  rw [isHomPreJJRepr_iff]
  have hsub : IsHomJJRepr H.plus V (ρ + lam) := h.toSubAdjacent
  have htw : ∀ x : A, V.twist ∘ₗ (-lam) x = (-lam) (H.twist x) ∘ₗ V.twist := fun x ↦ by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, h.comp_twist_right_apply]
  refine ⟨fun ⟨_, _, hcompat⟩ x y ↦ LinearMap.ext fun v ↦ ?_,
      fun hcomm ↦ ⟨hsub, htw, fun x y ↦ LinearMap.ext fun v ↦ ?_⟩⟩
  · have hc := DFunLike.congr_fun (hcompat x y) v
    have hr := h.mul_comp_twist_right_apply x y v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.sub_apply, map_neg, map_add, neg_neg] at hc
    have hhr :
        lam (H.twist y) (lam x v) + lam (H.mul x y) (V.twist v) +
          lam (H.twist y) (ρ x v) + ρ (H.twist x) (lam y v) = 0 := by
      rw [hr]
      abel
    have hhc :
        lam (H.twist x) (lam y v) + lam (H.mul x y) (V.twist v) +
          lam (H.twist y) (ρ x v) + ρ (H.twist x) (lam y v) = 0 := by
      have hsub0 := sub_eq_zero.mpr hc.symm
      rw [← hsub0]
      abel
    have hdiff : lam (H.twist x) (lam y v) - lam (H.twist y) (lam x v) = 0 := by
      calc lam (H.twist x) (lam y v) - lam (H.twist y) (lam x v)
          = (lam (H.twist x) (lam y v) + lam (H.mul x y) (V.twist v) +
                lam (H.twist y) (ρ x v) + ρ (H.twist x) (lam y v)) -
              (lam (H.twist y) (lam x v) + lam (H.mul x y) (V.twist v) +
                lam (H.twist y) (ρ x v) + ρ (H.twist x) (lam y v)) := by abel
        _ = 0 := by rw [hhc, hhr, sub_zero]
    exact sub_eq_zero.mp hdiff
  · have hc := DFunLike.congr_fun (hcomm x y) v
    have hr := h.mul_comp_twist_right_apply x y v
    simp only [LinearMap.comp_apply] at hc
    have hmul : lam (H.mul x y) (V.twist v) =
        -(lam (H.twist y) (lam x v)) - lam (H.twist y) (ρ x v) - ρ (H.twist x) (lam y v) := by
      calc lam (H.mul x y) (V.twist v)
          = (lam (H.twist y) (lam x v) + lam (H.mul x y) (V.twist v)) -
              lam (H.twist y) (lam x v) := by abel
        _ = (-(lam (H.twist y) (ρ x v)) - ρ (H.twist x) (lam y v)) -
              lam (H.twist y) (lam x v) := by rw [hr]
        _ = -(lam (H.twist y) (lam x v)) - lam (H.twist y) (ρ x v) -
              ρ (H.twist x) (lam y v) := by abel
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.sub_apply, map_neg, map_add, neg_neg]
    rw [hmul, hc]
    abel

end CommRingPart

section FieldPart

variable {K A M : Type*} [Field K] [AddCommGroup A] [AddCommGroup M] [Module K A] [Module K M]

/-- Three-way equivalence (`main.tex`, lines 838–850): for any representation `(V, ρ, lam)` of `H`
over a field `K` with `V.twist = φ.toLinearMap` (`φ : M ≃ₗ[K] M`), the following are equivalent:
1. `(V, ρ + lam, -lam)` is a representation of `H`;
2. `(dualTwistHomModule φ.symm.toLinearMap, dualAction H ρ φ.symm.toLinearMap,
   dualAction H lam φ.symm.toLinearMap)` is a representation of `H`;
3. `∀ x y : A, lam (H.twist x) ∘ₗ lam y = lam (H.twist y) ∘ₗ lam x`.
(Neither regularity of `H.twist` nor finite-dimensionality of `M` is required.) -/
theorem isHomPreJJRepr_dual_tfae {H : HomAlgebra K A} {V : HomModule K M}
    {ρ lam : A →ₗ[K] Module.End K M} {φ : M ≃ₗ[K] M}
    (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam) :
    List.TFAE
      [IsHomPreJJRepr H V (ρ + lam) (-lam),
        IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
          (dualAction H ρ φ.symm.toLinearMap) (dualAction H lam φ.symm.toLinearMap),
        ∀ x y : A, lam (H.twist x) ∘ₗ lam y = lam (H.twist y) ∘ₗ lam x] := by
  tfae_have 1 → 2 := fun hsum ↦ by
    have hd := hsum.dual hV
    simpa [dualAction_add, dualAction_neg] using hd
  tfae_have 2 → 1 := fun hd ↦
    h.sum_neg_of_dualRepr_of_injective hV hd (Module.eval_apply_injective K (V := M))
  tfae_have 1 ↔ 3 := isHomPreJJRepr_sum_neg_iff h
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` extracted from `isHomPreJJRepr_dual_tfae` (`main.tex`, lines
843–847). -/
theorem isHomPreJJRepr_sum_neg_iff_dualRepr {H : HomAlgebra K A} {V : HomModule K M}
    {ρ lam : A →ₗ[K] Module.End K M} {φ : M ≃ₗ[K] M}
    (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H V (ρ + lam) (-lam) ↔
      IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
        (dualAction H ρ φ.symm.toLinearMap) (dualAction H lam φ.symm.toLinearMap) :=
  (isHomPreJJRepr_dual_tfae hV h).out 1 2

/-- Equivalence `(ii) ↔ (iii)` extracted from `isHomPreJJRepr_dual_tfae` (`main.tex`, lines
845–848). -/
theorem isHomPreJJRepr_dualRepr_iff {H : HomAlgebra K A} {V : HomModule K M}
    {ρ lam : A →ₗ[K] Module.End K M} {φ : M ≃ₗ[K] M}
    (hV : V.twist = φ.toLinearMap) (h : IsHomPreJJRepr H V ρ lam) :
    IsHomPreJJRepr H (dualTwistHomModule φ.symm.toLinearMap)
        (dualAction H ρ φ.symm.toLinearMap) (dualAction H lam φ.symm.toLinearMap) ↔
      ∀ x y : A, lam (H.twist x) ∘ₗ lam y = lam (H.twist y) ∘ₗ lam x :=
  (isHomPreJJRepr_dual_tfae hV h).out 2 3

end FieldPart

end ThreeWayEquivalence

/-! ### 3. Counterexample on `leftPreJJHomAlg` and nontrivial positive witness -/

section CounterexampleAndWitness

/-- Counterexample to literal Proposition `` (`main.tex`, lines 833–836): on the
4-dimensional regular left Hom-pre-Jacobi–Jordan $\mathbb{Q}$-algebra `leftPreJJHomAlg` (with
`leftPreJJHomAlg.twist = leftPreJJTwistEquiv.toLinearMap`), the regular representation
`(leftPreJJHomAlg.toHomModule, leftPreJJHomAlg.mul, leftPreJJHomAlg.mul.flip)` holds, yet
neither `(dualTwistHomModule leftPreJJTwistEquiv.symm.toLinearMap, dualAction ... L,
dualAction ... R)` nor `(leftPreJJHomAlg.toHomModule, L + R, -R)` is a representation of
`leftPreJJHomAlg`. -/
theorem leftPreJJ_dualRepr_counterexample :
    Nontrivial (ℚ × ℚ × ℚ × ℚ) ∧
      IsLeftHomPreJacobiJordan leftPreJJHomAlg ∧
      leftPreJJHomAlg.twist = leftPreJJTwistEquiv.toLinearMap ∧
      IsHomPreJJRepr leftPreJJHomAlg leftPreJJHomAlg.toHomModule
        leftPreJJHomAlg.mul leftPreJJHomAlg.mul.flip ∧
      ¬ IsHomPreJJRepr leftPreJJHomAlg
        (dualTwistHomModule leftPreJJTwistEquiv.symm.toLinearMap)
        (dualAction leftPreJJHomAlg leftPreJJHomAlg.mul leftPreJJTwistEquiv.symm.toLinearMap)
        (dualAction leftPreJJHomAlg leftPreJJHomAlg.mul.flip
          leftPreJJTwistEquiv.symm.toLinearMap) ∧
      ¬ IsHomPreJJRepr leftPreJJHomAlg leftPreJJHomAlg.toHomModule
        (leftPreJJHomAlg.mul + leftPreJJHomAlg.mul.flip) (-leftPreJJHomAlg.mul.flip) := by
  have hH : IsLeftHomPreJacobiJordan leftPreJJHomAlg := leftPreJJ_witness.2.1
  have hreg : IsHomPreJJRepr leftPreJJHomAlg leftPreJJHomAlg.toHomModule
      leftPreJJHomAlg.mul leftPreJJHomAlg.mul.flip :=
    hH.isHomPreJJRepr_regular
  have hfail : ¬ ∀ x y : ℚ × ℚ × ℚ × ℚ,
      leftPreJJHomAlg.mul.flip (leftPreJJHomAlg.twist x) ∘ₗ leftPreJJHomAlg.mul.flip y =
        leftPreJJHomAlg.mul.flip (leftPreJJHomAlg.twist y) ∘ₗ leftPreJJHomAlg.mul.flip x := by
    intro hcomm
    have hval := DFunLike.congr_fun (hcomm (1, 0, 0, 0) (0, 1, 0, 0)) (1, 0, 0, 0)
    have h3 := congrArg (fun p : ℚ × ℚ × ℚ × ℚ ↦ p.2.2.2) hval
    simp at h3
  refine ⟨inferInstance, hH, rfl, hreg, fun hd ↦ ?_, fun hsum ↦ ?_⟩
  · exact hfail ((isHomPreJJRepr_dualRepr_iff
      (φ := leftPreJJTwistEquiv) rfl hreg).mp hd)
  · exact hfail ((isHomPreJJRepr_sum_neg_iff hreg).mp hsum)

/-- Nontrivial positive non-vacuity witness for `isHomPreJJRepr_dual_tfae` on `leftPreJJHomAlg`
and `M = ℚ × ℚ × ℚ` with non-identity twist `φ(u₀, u₁, u₂) = (u₀, 2 u₁, 4 u₂)`: all three
equivalent conditions hold simultaneously with `ρ ≠ 0`, `lam ≠ 0`, `ρ + lam ≠ 0`,
and `lam (leftPreJJHomAlg.twist x) ∘ₗ lam y ≠ 0`. -/
theorem leftPreJJ_dualRepr_tfae_witness :
    ∃ (V : HomModule ℚ (ℚ × ℚ × ℚ))
      (φ : (ℚ × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ × ℚ))
      (ρ lam : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ × ℚ)),
      V.twist = φ.toLinearMap ∧
        V.twist ≠ LinearMap.id ∧
        IsHomPreJJRepr leftPreJJHomAlg V ρ lam ∧
        IsHomPreJJRepr leftPreJJHomAlg V (ρ + lam) (-lam) ∧
        IsHomPreJJRepr leftPreJJHomAlg (dualTwistHomModule φ.symm.toLinearMap)
          (dualAction leftPreJJHomAlg ρ φ.symm.toLinearMap)
          (dualAction leftPreJJHomAlg lam φ.symm.toLinearMap) ∧
        (∀ x y : ℚ × ℚ × ℚ × ℚ,
          lam (leftPreJJHomAlg.twist x) ∘ₗ lam y =
            lam (leftPreJJHomAlg.twist y) ∘ₗ lam x) ∧
        ρ ≠ 0 ∧ lam ≠ 0 ∧ (ρ + lam) ≠ 0 ∧
          ∃ x y : ℚ × ℚ × ℚ × ℚ, lam (leftPreJJHomAlg.twist x) ∘ₗ lam y ≠ 0 := by
  let φ : (ℚ × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ × ℚ) :=
    { toFun := fun u ↦ (u.1, 2 * u.2.1, 4 * u.2.2)
      invFun := fun u ↦ (u.1, u.2.1 / 2, u.2.2 / 4)
      left_inv := fun u ↦ by ext <;> simp
      right_inv := fun u ↦ by ext <;> dsimp <;> ring
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  let V : HomModule ℚ (ℚ × ℚ × ℚ) := ⟨φ.toLinearMap⟩
  let ρ : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ × ℚ) :=
    { toFun := fun x ↦
        { toFun := fun u ↦ (0, -x.1 * u.1, 0)
          map_add' := fun _ _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }
  let lam : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ × ℚ) :=
    { toFun := fun x ↦
        { toFun := fun u ↦ (0, x.1 * u.1, x.1 * u.2.1)
          map_add' := fun _ _ ↦ by ext <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring }
  have hrep : IsHomPreJJRepr leftPreJJHomAlg V ρ lam := by
    refine isHomPreJJRepr_iff_pointwise.mpr
      ⟨fun x u ↦ ?_, fun x y u ↦ ?_, fun x u ↦ ?_, fun x y u ↦ ?_⟩
    · ext <;> simp [V, φ, ρ]; ring
    · ext <;> simp [V, φ, ρ]
    · ext <;> simp [V, φ, lam] <;> ring
    · ext <;> simp [V, φ, ρ, lam]
  have hcomm : ∀ x y : ℚ × ℚ × ℚ × ℚ,
      lam (leftPreJJHomAlg.twist x) ∘ₗ lam y = lam (leftPreJJHomAlg.twist y) ∘ₗ lam x :=
    fun x y ↦ LinearMap.ext fun u ↦ by ext <;> simp [lam]; ring
  have hsum : IsHomPreJJRepr leftPreJJHomAlg V (ρ + lam) (-lam) :=
    (isHomPreJJRepr_sum_neg_iff hrep).mpr hcomm
  have hd : IsHomPreJJRepr leftPreJJHomAlg (dualTwistHomModule φ.symm.toLinearMap)
      (dualAction leftPreJJHomAlg ρ φ.symm.toLinearMap)
      (dualAction leftPreJJHomAlg lam φ.symm.toLinearMap) :=
    (isHomPreJJRepr_dualRepr_iff rfl hrep).mpr hcomm
  refine ⟨V, φ, ρ, lam, rfl, fun h ↦ ?_, hrep, hsum, hd, hcomm, fun h ↦ ?_, fun h ↦ ?_,
      fun h ↦ ?_, (1, 0, 0, 0), (1, 0, 0, 0), fun h ↦ ?_⟩
  · have h1 := congrArg (fun u : ℚ × ℚ × ℚ ↦ u.2.1) (DFunLike.congr_fun h (0, 1, 0))
    simp [V, φ] at h1
  · have h1 := congrArg (fun u : ℚ × ℚ × ℚ ↦ u.2.1)
      (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0, 0, 0)) (1, 0, 0))
    simp [ρ] at h1
  · have h1 := congrArg (fun u : ℚ × ℚ × ℚ ↦ u.2.1)
      (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0, 0, 0)) (1, 0, 0))
    simp [lam] at h1
  · have h2 := congrArg (fun u : ℚ × ℚ × ℚ ↦ u.2.2)
      (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0, 0, 0)) (0, 1, 0))
    simp [ρ, lam] at h2
  · have h2 := congrArg (fun u : ℚ × ℚ × ℚ ↦ u.2.2) (DFunLike.congr_fun h (1, 0, 0))
    simp [lam] at h2

end CounterexampleAndWitness

end Papers.arxiv_2105_14650
