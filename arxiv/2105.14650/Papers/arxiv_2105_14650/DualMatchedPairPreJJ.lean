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

public import Papers.arxiv_2105_14650.DualRepPreJJ
public import Papers.arxiv_2105_14650.MatchedPairPreJJ

/-!
# Dual Matched Pairs of Left Hom-Pre-Jacobi–Jordan Algebras (`arXiv:2105.14650`)

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines 991–997) under standard Lean axioms:
the induced dual twist equivalence `dualMapTwistEquiv`, the reflexive double-dual pullback action
`dualPullbackAction`, the pulled-back coadjoint representation `IsHomPreJJRepr.dualPullback`, the
unconditional sub-adjacent reduction `isHomPreJJMatchedPair_coadjoint_toSubAdjacent`, the full
dual matched-pair equivalence `isHomPreJJMatchedPair_coadjoint_iff`, and concrete non-vacuity
witnesses on `leftPreJJHomAlg` and a 3-dimensional pair where all four actions and both products
are nonzero.

## Main declarations

- `dualMapTwistEquiv`, `dualMapTwistEquiv_apply`, `dualMapTwistEquiv_symm_apply`,
  `dualMapTwistEquiv_toLinearMap`:
  linear equivalence `(e⁻¹)* : Module.Dual R A ≃ₗ[R] Module.Dual R A` induced by
  `e : A ≃ₗ[R] A`.
- `dualPullbackAction`, `dualPullbackAction_def`, `dualPullbackAction_apply`,
  `dualPullbackAction_add`, `dualPullbackAction_neg`, `dual_dualPullbackAction_apply`:
  conjugation of `dualAction H' f e.toLinearMap.dualMap` along `Module.evalEquiv R A` under
  `[Module.IsReflexive R A]`.
- `IsHomPreJJRepr.dualPullback`:
  coadjoint representation `(Ls' + Rs', -Rs')` of `H'` on `H.toHomModule`.
- `isHomPreJJMatchedPair_coadjoint_toSubAdjacent`, `isHomPreJJMatchedPair_coadjoint_iff`:
  characterization of when `(H.plus, H'.plus, Ls, Ls')` is a Hom-Jacobi–Jordan matched pair
  versus `(H, H', Ls + Rs, -Rs, Ls' + Rs', -Rs')` being a left Hom-pre-Jacobi–Jordan matched
  pair (`main.tex`, lines 991–997).
- `leftPreJJ_coadjoint_matchedPair_witness`, `dualPair_coadjoint_matchedPair_witness`:
  concrete non-vacuity witnesses over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 991–997):
  dual matched-pair Proposition relating Hom-Jacobi–Jordan matched pairs on
  `(A^C, (A^*)^C, L^*, \mathcal{L}^*)` and left Hom-pre-Jacobi–Jordan matched pairs on
  `(A, A^*, L^* + R^*, -R^*, \mathcal{L}^* + \mathcal{R}^*, -\mathcal{R}^*)`.

## Formalization Notes

- Line 994 prints `(A^,(A^*)^C, L^*, \mathcal{L}^*)` with missing exponent `C` on `A`.
- The Proposition at lines 992–997 omits the reflexivity hypothesis `[Module.IsReflexive R A]`
  needed to identify `A**` with `A` via `Module.evalEquiv R A` (automatic in finite dimension), as
  well as explicit regularity `H.twist = e.toLinearMap` (`e : A ≃ₗ[R] A`) and
  `H'.twist = e.symm.toLinearMap.dualMap`.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Dual twist equivalence, pullback action, and dual coadjoint representation -/

section DualPullback

section TwistEquiv

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The dual twist equivalence `(e⁻¹)* : Module.Dual R A ≃ₗ[R] Module.Dual R A` induced by
`e : A ≃ₗ[R] A`. -/
def dualMapTwistEquiv (e : A ≃ₗ[R] A) : Module.Dual R A ≃ₗ[R] Module.Dual R A where
  toFun := e.symm.toLinearMap.dualMap
  map_add' := map_add e.symm.toLinearMap.dualMap
  map_smul' := map_smul e.symm.toLinearMap.dualMap
  invFun := e.toLinearMap.dualMap
  left_inv ξ := by ext x; simp
  right_inv η := by ext x; simp

/-- Forward evaluation of `dualMapTwistEquiv`. -/
@[simp, grind =]
theorem dualMapTwistEquiv_apply (e : A ≃ₗ[R] A) (ξ : Module.Dual R A) :
    dualMapTwistEquiv e ξ = e.symm.toLinearMap.dualMap ξ := by rfl

/-- Inverse evaluation of `dualMapTwistEquiv`. -/
@[simp, grind =]
theorem dualMapTwistEquiv_symm_apply (e : A ≃ₗ[R] A) (η : Module.Dual R A) :
    (dualMapTwistEquiv e).symm η = e.toLinearMap.dualMap η := by rfl

/-- Underlying linear map of `dualMapTwistEquiv e`. -/
@[simp, grind =]
theorem dualMapTwistEquiv_toLinearMap (e : A ≃ₗ[R] A) :
    (dualMapTwistEquiv e).toLinearMap = e.symm.toLinearMap.dualMap := by rfl

/-- Underlying linear map of `(dualMapTwistEquiv e).symm`. -/
theorem dualMapTwistEquiv_symm_toLinearMap (e : A ≃ₗ[R] A) :
    (dualMapTwistEquiv e).symm.toLinearMap = e.toLinearMap.dualMap := by rfl

end TwistEquiv

section PullbackAction

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module.IsReflexive R A]

/-- Pullback of a dual-space action `f : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A)`
along `Module.evalEquiv R A`, given by conjugating `dualAction H' f e.toLinearMap.dualMap` by
`Module.evalEquiv R A`. -/
noncomputable def dualPullbackAction (e : A ≃ₗ[R] A) (H' : HomAlgebra R (Module.Dual R A))
    (f : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A)) :
    Module.Dual R A →ₗ[R] Module.End R A where
  toFun ξ := (Module.evalEquiv R A).symm.toLinearMap ∘ₗ
    dualAction H' f e.toLinearMap.dualMap ξ ∘ₗ (Module.evalEquiv R A).toLinearMap
  map_add' ξ₁ ξ₂ := by ext x; simp
  map_smul' r ξ := by ext x; simp

/-- Definitional unfolding of `dualPullbackAction`. -/
theorem dualPullbackAction_def (e : A ≃ₗ[R] A) (H' : HomAlgebra R (Module.Dual R A))
    (f : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A)) (ξ : Module.Dual R A) :
    dualPullbackAction e H' f ξ =
      (Module.evalEquiv R A).symm.toLinearMap ∘ₗ
        dualAction H' f e.toLinearMap.dualMap ξ ∘ₗ (Module.evalEquiv R A).toLinearMap := by rfl

/-- Pointwise evaluation of `dualPullbackAction`. -/
@[simp, grind =]
theorem dualPullbackAction_apply (e : A ≃ₗ[R] A) (H' : HomAlgebra R (Module.Dual R A))
    (f : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A))
    (ξ : Module.Dual R A) (x : A) :
    dualPullbackAction e H' f ξ x =
      (Module.evalEquiv R A).symm
        (dualAction H' f e.toLinearMap.dualMap ξ (Module.evalEquiv R A x)) := by rfl

/-- `dualPullbackAction` is additive in the action map `f`. -/
@[simp, grind =]
theorem dualPullbackAction_add (e : A ≃ₗ[R] A) (H' : HomAlgebra R (Module.Dual R A))
    (f₁ f₂ : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A)) :
    dualPullbackAction e H' (f₁ + f₂) =
      dualPullbackAction e H' f₁ + dualPullbackAction e H' f₂ := by ext ξ x; simp

/-- `dualPullbackAction` commutes with negation of the action map `f`. -/
@[simp, grind =]
theorem dualPullbackAction_neg (e : A ≃ₗ[R] A) (H' : HomAlgebra R (Module.Dual R A))
    (f : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A)) :
    dualPullbackAction e H' (-f) = -dualPullbackAction e H' f := by ext ξ x; simp

/-- Pairing identity for `dualPullbackAction`: evaluating `η : Module.Dual R A` on
`dualPullbackAction e H' f ξ x` equals `f (H'.twist ξ) η (e (e x))`. -/
theorem dual_dualPullbackAction_apply (e : A ≃ₗ[R] A) (H' : HomAlgebra R (Module.Dual R A))
    (f : Module.Dual R A →ₗ[R] Module.End R (Module.Dual R A))
    (ξ η : Module.Dual R A) (x : A) :
    η (dualPullbackAction e H' f ξ x) = f (H'.twist ξ) η (e (e x)) := by
  simp [Module.evalEquiv_apply]

private lemma isHomPreJJRepr_conj_linearEquiv {B M₁ M₂ : Type*} [AddCommGroup B]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module R B] [Module R M₁] [Module R M₂]
    {H : HomAlgebra R B} {V₁ : HomModule R M₁} {V₂ : HomModule R M₂}
    {ρ₁ lam₁ : B →ₗ[R] Module.End R M₁} {ρ₂ lam₂ : B →ₗ[R] Module.End R M₂}
    (ev : M₁ ≃ₗ[R] M₂)
    (htw : ∀ u : M₁, V₁.twist u = ev.symm (V₂.twist (ev u)))
    (hρ : ∀ (x : B) (u : M₁), ρ₁ x u = ev.symm (ρ₂ x (ev u)))
    (hlam : ∀ (x : B) (u : M₁), lam₁ x u = ev.symm (lam₂ x (ev u)))
    (hrep : IsHomPreJJRepr H V₂ ρ₂ lam₂) :
    IsHomPreJJRepr H V₁ ρ₁ lam₁ := by
  refine isHomPreJJRepr_iff_pointwise.mpr ⟨fun x u ↦ ?_, fun x y u ↦ ?_,
      fun x u ↦ ?_, fun x y u ↦ ?_⟩
  · simp only [htw, hρ, LinearEquiv.apply_symm_apply, hrep.comp_twist_left_apply]
  · simp only [hρ, htw, LinearEquiv.apply_symm_apply, hrep.plus_mul_comp_apply, map_sub, map_neg]
  · simp only [htw, hlam, LinearEquiv.apply_symm_apply, hrep.comp_twist_right_apply]
  · have h4 := congrArg ev.symm (hrep.mul_comp_twist_right_apply x y (ev u))
    simpa only [hlam, hρ, htw, LinearEquiv.apply_symm_apply, map_add, map_sub, map_neg] using h4

/-- Pulling back the coadjoint representation of a left Hom-pre-Jacobi–Jordan algebra `H'`
on `Module.Dual R A` along `Module.evalEquiv R A` gives a representation
`(H.toHomModule, Ls' + Rs', -Rs')` of `H'`. -/
theorem IsHomPreJJRepr.dualPullback {H : HomAlgebra R A}
    {H' : HomAlgebra R (Module.Dual R A)} {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (he' : H'.twist = e.symm.toLinearMap.dualMap)
    (hH' : IsLeftHomPreJacobiJordan H') :
    IsHomPreJJRepr H' H.toHomModule
      (dualPullbackAction e H' H'.mul + dualPullbackAction e H' H'.mul.flip)
      (-dualPullbackAction e H' H'.mul.flip) := by
  have hcoadj := hH'.isHomPreJJRepr_coadjoint (e := dualMapTwistEquiv e) he'
  refine isHomPreJJRepr_conj_linearEquiv (Module.evalEquiv R A) (fun u ↦ ?_)
    (fun ξ u ↦ ?_) (fun ξ u ↦ ?_) hcoadj
  · have htw := dualTwistHomModule_doubleDual_eval e u
    rw [dualMapTwistEquiv_symm_toLinearMap, Module.evalEquiv_apply, htw,
      ← Module.evalEquiv_apply R A, (Module.evalEquiv R A).symm_apply_apply, he,
      LinearEquiv.coe_coe]
  · simp only [LinearMap.add_apply, dualPullbackAction_apply,
      dualMapTwistEquiv_symm_toLinearMap, map_add]
  · simp only [LinearMap.neg_apply, dualPullbackAction_apply,
      dualMapTwistEquiv_symm_toLinearMap, map_neg]

end PullbackAction

end DualPullback

/-! ### 2. Dual matched-pair Proposition (`main.tex`, lines 991–997) -/

section DualMatchedPair

section NonReflexiveHelpers

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma twist_symm_mul_cancel_left (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (a b : A) :
    e.symm (H.mul (e a) b) = H.mul a (e.symm b) := by
  apply e.injective
  have hm := H.map_mul a (e.symm b); rw [he] at hm
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm ⊢; exact hm.symm

private lemma twist_symm_mul_cancel_right (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (a b : A) :
    e.symm (H.mul a (e b)) = H.mul (e.symm a) b := by
  apply e.injective
  have hm := H.map_mul (e.symm a) b; rw [he] at hm
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm ⊢; exact hm.symm

private lemma twist_symm_sq_mul_twist_sq (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (a b : A) :
    e.symm (e.symm (H.mul (e (e a)) (e (e b)))) = H.mul a b := by
  rw [twist_symm_mul_cancel_left H he, LinearEquiv.symm_apply_apply,
    twist_symm_mul_cancel_left H he, LinearEquiv.symm_apply_apply]

private lemma dualAction_sum_twist_eval (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (x y : A) (ζ : Module.Dual R A) :
    (dualAction H H.mul e.symm.toLinearMap +
        dualAction H H.mul.flip e.symm.toLinearMap) (H.twist x) ζ (e (e y)) =
      ζ (H.plus.mul x y) := by
  simp only [LinearMap.add_apply, dualAction_apply_apply, LinearEquiv.coe_coe,
    LinearMap.flip_apply, HomAlgebra.plus_mul_apply, map_add]
  rw [he]
  simp only [LinearEquiv.coe_coe, twist_symm_sq_mul_twist_sq H he x y,
    twist_symm_sq_mul_twist_sq H he y x]

private lemma dualTwist_sq_eval_mul_left (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (x w : A) (η : Module.Dual R A) :
    (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (H.mul (e x) w) =
      dualAction H H.mul e.symm.toLinearMap x η w := by
  simp only [dualMapTwistEquiv_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe,
    dualAction_apply_apply, he]

private lemma dualTwist_sq_eval_mul_right (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (x w : A) (η : Module.Dual R A) :
    (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (H.mul w (e x)) =
      dualAction H H.mul.flip e.symm.toLinearMap x η w := by
  simp only [dualMapTwistEquiv_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe,
    dualAction_apply_apply, LinearMap.flip_apply, he]

private lemma dualTwist_sq_eval_plus_mul_twist (H : HomAlgebra R A) {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (w y : A) (η : Module.Dual R A) :
    (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (H.plus.mul w (e y)) =
      (dualAction H H.mul e.symm.toLinearMap + dualAction H H.mul.flip e.symm.toLinearMap) w
        (dualMapTwistEquiv e η) (e (e y)) := by
  simp only [HomAlgebra.plus_mul_apply, map_add, dualMapTwistEquiv_apply,
    LinearMap.dualMap_apply, LinearEquiv.coe_coe, LinearMap.add_apply, dualAction_apply_apply,
    LinearMap.flip_apply, he]
  rw [twist_symm_mul_cancel_left H he w (e (e y)), twist_symm_mul_cancel_right H he (e (e y)) w,
    LinearEquiv.symm_apply_apply]

end NonReflexiveHelpers

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module.IsReflexive R A]

private lemma dualTwist_sq_eval_dualPullback_left (e : A ≃ₗ[R] A)
    {H' : HomAlgebra R (Module.Dual R A)} (he' : H'.twist = e.symm.toLinearMap.dualMap)
    (ζ η : Module.Dual R A) (x : A) :
    (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (dualPullbackAction e H' H'.mul ζ (e x)) =
      H'.mul ζ (dualMapTwistEquiv e η) (e (e x)) := by
  rw [dual_dualPullbackAction_apply]
  have hm := H'.map_mul ζ (dualMapTwistEquiv e η)
  simp only [he', dualMapTwistEquiv_apply] at hm ⊢; rw [← hm]; simp [LinearMap.dualMap_apply]

private lemma dualTwist_sq_eval_dualPullback_right (e : A ≃ₗ[R] A)
    {H' : HomAlgebra R (Module.Dual R A)} (he' : H'.twist = e.symm.toLinearMap.dualMap)
    (ζ η : Module.Dual R A) (x : A) :
    (dualMapTwistEquiv e (dualMapTwistEquiv e η))
        (dualPullbackAction e H' H'.mul.flip ζ (e x)) =
      H'.mul (dualMapTwistEquiv e η) ζ (e (e x)) := by
  rw [dual_dualPullbackAction_apply]
  have hm := H'.map_mul (dualMapTwistEquiv e η) ζ
  simp only [he', LinearMap.flip_apply, dualMapTwistEquiv_apply] at hm ⊢
  rw [← hm]; simp [LinearMap.dualMap_apply]

private lemma dualTwist_sq_eval_dualPullback_twist (e : A ≃ₗ[R] A)
    {H' : HomAlgebra R (Module.Dual R A)} (he' : H'.twist = e.symm.toLinearMap.dualMap)
    (ξ η : Module.Dual R A) (w : A) :
    (dualMapTwistEquiv e (dualMapTwistEquiv e η))
        ((dualPullbackAction e H' H'.mul + dualPullbackAction e H' H'.mul.flip)
          (H'.twist ξ) w) = H'.plus.mul ξ η w := by
  have h1 := DFunLike.congr_fun (H'.map_mul (H'.twist ξ) (H'.twist η)) (e (e w))
  have h2 := DFunLike.congr_fun (H'.map_mul (H'.twist η) (H'.twist ξ)) (e (e w))
  rw [← H'.map_mul ξ η] at h1; rw [← H'.map_mul η ξ] at h2
  simp only [he', LinearMap.dualMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at h1 h2
  simp only [LinearMap.add_apply, map_add, dual_dualPullbackAction_apply,
    HomAlgebra.plus_mul_apply, he', dualMapTwistEquiv_apply, LinearMap.flip_apply]
  rw [← h1, ← h2]

private lemma coadjoint_mppHJJ1_of_mpHJJ2 {H : HomAlgebra R A}
    {H' : HomAlgebra R (Module.Dual R A)} {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (he' : H'.twist = e.symm.toLinearMap.dualMap)
    (hmp2 : ∀ (ξ : Module.Dual R A) (x y : A),
      dualPullbackAction e H' H'.mul (H'.plus.twist ξ) (H.plus.mul x y) +
        H.plus.mul (dualPullbackAction e H' H'.mul ξ x) (H.plus.twist y) +
        H.plus.mul (dualPullbackAction e H' H'.mul ξ y) (H.plus.twist x) +
        dualPullbackAction e H' H'.mul (dualAction H H.mul e.symm.toLinearMap x ξ)
          (H.plus.twist y) +
        dualPullbackAction e H' H'.mul (dualAction H H.mul e.symm.toLinearMap y ξ)
          (H.plus.twist x) = 0)
    (x : A) (ξ η : Module.Dual R A) :
    let Ls := dualAction H H.mul e.symm.toLinearMap
    let Rs := dualAction H H.mul.flip e.symm.toLinearMap
    let Ls' := dualPullbackAction e H' H'.mul
    let Rs' := dualPullbackAction e H' H'.mul.flip
    (Ls + Rs) (H.twist x) (H'.mul ξ η) =
      -(Ls + Rs) ((Ls' + Rs') ξ x + (-Rs') ξ x) (H'.twist η) -
        H'.mul ((Ls + Rs) x ξ + (-Rs) x ξ) (H'.twist η) -
        (-Rs) ((-Rs') η x) (H'.twist ξ) -
        H'.mul (H'.twist ξ) ((Ls + Rs) x η) := by
  intro Ls Rs Ls' Rs'
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
  ext z
  let y : A := e.symm (e.symm z)
  have hz : z = e (e y) := by simp [y]
  rw [hz, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.zero_apply]
  have h2 := congrArg (fun w ↦ (dualMapTwistEquiv e (dualMapTwistEquiv e η)) w) (hmp2 ξ x y)
  simp only [map_add, map_zero, HomAlgebra.plus_twist] at h2
  have t1 :
      (Ls + Rs) (H.twist x) (H'.mul ξ η) (e (e y)) =
        (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (Ls' (H'.twist ξ) (H.plus.mul x y)) := by
    rw [dualAction_sum_twist_eval H he x y (H'.mul ξ η), dual_dualPullbackAction_apply]
    have hmul := DFunLike.congr_fun
      (H'.map_mul (H'.twist ξ) (H'.twist η)) (e (e (H.plus.mul x y)))
    rw [← H'.map_mul ξ η] at hmul
    simp only [he', LinearMap.dualMap_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at hmul
    simp only [he', dualMapTwistEquiv_apply]; exact hmul
  have t2 :
      (Ls + Rs) ((Ls' + Rs') ξ x + (-Rs') ξ x) (H'.twist η) (e (e y)) =
        (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (H.plus.mul (Ls' ξ x) (H.twist y)) := by
    have hsum : (Ls' + Rs') ξ x + (-Rs') ξ x = Ls' ξ x := by simp
    rw [hsum, he', he, LinearEquiv.coe_coe, ← dualMapTwistEquiv_apply,
      dualTwist_sq_eval_plus_mul_twist H he (Ls' ξ x) y η]
  have t3 :
      H'.mul ((Ls + Rs) x ξ + (-Rs) x ξ) (H'.twist η) (e (e y)) =
        (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (Ls' (Ls x ξ) (H.twist y)) := by
    simp only [LinearMap.add_apply, LinearMap.neg_apply, add_neg_cancel_right]
    rw [he', he, LinearEquiv.coe_coe, ← dualMapTwistEquiv_apply]
    exact (dualTwist_sq_eval_dualPullback_left e he' (Ls x ξ) η y).symm
  have t4 :
      (-Rs) ((-Rs') η x) (H'.twist ξ) (e (e y)) =
        (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (Ls' (Ls y ξ) (H.twist x)) := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    rw [he, LinearEquiv.coe_coe, dualTwist_sq_eval_dualPullback_left e he' (Ls y ξ) η x]
    have hlhs : Rs (Rs' η x) (H'.twist ξ) (e (e y)) = Ls y ξ (Rs' η x) := by
      simp only [Rs, Ls, dualAction_apply_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
        he, he', LinearMap.dualMap_apply]
      rw [twist_symm_mul_cancel_right H he (e (e y)) (Rs' η x), LinearEquiv.symm_apply_apply]
    rw [hlhs, dual_dualPullbackAction_apply, he']; simp [dualMapTwistEquiv_apply]
  have t5 :
      H'.mul (H'.twist ξ) ((Ls + Rs) x η) (e (e y)) =
        (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (H.plus.mul (Ls' ξ y) (H.twist x)) := by
    rw [← dual_dualPullbackAction_apply e H' H'.mul ξ ((Ls + Rs) x η) y,
      he, LinearEquiv.coe_coe, add_comm]
    simp only [HomAlgebra.plus_mul_apply, map_add, LinearMap.add_apply]
    rw [dualTwist_sq_eval_mul_left H he x (Ls' ξ y) η,
      dualTwist_sq_eval_mul_right H he x (Ls' ξ y) η, add_comm]
  dsimp only [Ls, Rs, Ls', Rs'] at t1 t2 t3 t4 t5 ⊢
  rw [t1, t2, t3, t4, t5, ← h2]; abel

private lemma coadjoint_mppHJJ3_of_mpHJJ1 {H : HomAlgebra R A}
    {H' : HomAlgebra R (Module.Dual R A)} {e : A ≃ₗ[R] A}
    (he : H.twist = e.toLinearMap) (he' : H'.twist = e.symm.toLinearMap.dualMap)
    (hmp1 : ∀ (x : A) (ξ η : Module.Dual R A),
      dualAction H H.mul e.symm.toLinearMap (H.plus.twist x) (H'.plus.mul ξ η) +
        H'.plus.mul (dualAction H H.mul e.symm.toLinearMap x ξ) (H'.plus.twist η) +
        H'.plus.mul (dualAction H H.mul e.symm.toLinearMap x η) (H'.plus.twist ξ) +
        dualAction H H.mul e.symm.toLinearMap (dualPullbackAction e H' H'.mul ξ x)
          (H'.plus.twist η) +
        dualAction H H.mul e.symm.toLinearMap (dualPullbackAction e H' H'.mul η x)
          (H'.plus.twist ξ) = 0)
    (ξ : Module.Dual R A) (x y : A) :
    let Ls := dualAction H H.mul e.symm.toLinearMap
    let Rs := dualAction H H.mul.flip e.symm.toLinearMap
    let Ls' := dualPullbackAction e H' H'.mul
    let Rs' := dualPullbackAction e H' H'.mul.flip
    (Ls' + Rs') (H'.twist ξ) (H.mul x y) =
      -(Ls' + Rs') ((Ls + Rs) x ξ + (-Rs) x ξ) (H.twist y) -
        H.mul ((Ls' + Rs') ξ x + (-Rs') ξ x) (H.twist y) -
        (-Rs') ((-Rs) y ξ) (H.twist x) - H.mul (H.twist x) ((Ls' + Rs') ξ y) := by
  intro Ls Rs Ls' Rs'
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
  apply (Module.evalEquiv R A).injective; ext ζ
  let η : Module.Dual R A := (dualMapTwistEquiv e).symm ((dualMapTwistEquiv e).symm ζ)
  have hζ : ζ = dualMapTwistEquiv e (dualMapTwistEquiv e η) := by ext w; simp [η]
  rw [hζ, map_zero, LinearMap.zero_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    map_add, map_add, map_add, map_add]
  have h1 := DFunLike.congr_fun (hmp1 x ξ η) (e (e y))
  simp only [LinearMap.add_apply, LinearMap.zero_apply, HomAlgebra.plus_twist] at h1
  have t1 :
      (dualMapTwistEquiv e (dualMapTwistEquiv e η)) ((Ls' + Rs') (H'.twist ξ) (H.mul x y)) =
        Ls (H.twist x) (H'.plus.mul ξ η) (e (e y)) := by
    rw [dualTwist_sq_eval_dualPullback_twist e he' ξ η (H.mul x y)]
    simp only [Ls, dualAction_apply_apply, LinearEquiv.coe_coe, he,
      twist_symm_sq_mul_twist_sq H he x y]
  have t2 :
      (dualMapTwistEquiv e (dualMapTwistEquiv e η))
          ((Ls' + Rs') ((Ls + Rs) x ξ + (-Rs) x ξ) (H.twist y)) =
        H'.plus.mul (Ls x ξ) (H'.twist η) (e (e y)) := by
    have hsum : (Ls + Rs) x ξ + (-Rs) x ξ = Ls x ξ := by simp
    rw [hsum, he, LinearEquiv.coe_coe]; simp only [LinearMap.add_apply, map_add]
    dsimp only [Ls', Rs']
    rw [dualTwist_sq_eval_dualPullback_left e he' (Ls x ξ) η y,
      dualTwist_sq_eval_dualPullback_right e he' (Ls x ξ) η y, he', ← dualMapTwistEquiv_apply]
    simp only [HomAlgebra.plus_mul_apply, LinearMap.add_apply]
  have t3 :
      (dualMapTwistEquiv e (dualMapTwistEquiv e η))
          (H.mul ((Ls' + Rs') ξ x + (-Rs') ξ x) (H.twist y)) =
        Ls (Ls' ξ x) (H'.twist η) (e (e y)) := by
    have hsum : (Ls' + Rs') ξ x + (-Rs') ξ x = Ls' ξ x := by simp
    rw [hsum, he, LinearEquiv.coe_coe]
    simp only [Ls, dualAction_apply_apply, LinearEquiv.coe_coe, he, he',
      dualMapTwistEquiv_apply, LinearMap.dualMap_apply]
    rw [twist_symm_mul_cancel_left H he (Ls' ξ x) (e (e y)), LinearEquiv.symm_apply_apply]
  have t4 :
      (dualMapTwistEquiv e (dualMapTwistEquiv e η)) ((-Rs') ((-Rs) y ξ) (H.twist x)) =
        Ls (Ls' η x) (H'.twist ξ) (e (e y)) := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    rw [he, LinearEquiv.coe_coe, dualTwist_sq_eval_dualPullback_right e he' (Rs y ξ) η x,
      dualMapTwistEquiv_apply, ← he']
    have hrhs : Ls (Ls' η x) (H'.twist ξ) (e (e y)) = Rs y ξ (Ls' η x) := by
      simp only [Ls, Rs, dualAction_apply_apply, LinearEquiv.coe_coe, he, he',
        LinearMap.dualMap_apply, LinearMap.flip_apply]
      rw [twist_symm_mul_cancel_left H he (Ls' η x) (e (e y)), LinearEquiv.symm_apply_apply]
    rw [hrhs]; exact (dual_dualPullbackAction_apply e H' H'.mul η (Rs y ξ) x).symm
  have t5 :
      (dualMapTwistEquiv e (dualMapTwistEquiv e η)) (H.mul (H.twist x) ((Ls' + Rs') ξ y)) =
        H'.plus.mul (Ls x η) (H'.twist ξ) (e (e y)) := by
    rw [he, LinearEquiv.coe_coe, dualTwist_sq_eval_mul_left H he x ((Ls' + Rs') ξ y) η]
    dsimp only [Ls, Ls', Rs']
    simp only [LinearMap.add_apply, map_add, dual_dualPullbackAction_apply,
      HomAlgebra.plus_mul_apply, LinearMap.flip_apply,
      add_comm (H'.mul (dualAction H H.mul e.symm.toLinearMap x η) (H'.twist ξ))]
  dsimp only [Ls, Rs, Ls', Rs'] at t1 t2 t3 t4 t5 ⊢
  rw [t1, t2, t3, t4, t5, ← h1]; abel

private lemma mppHJJ2_of_mpHJJ1_sub {B₁ B₂ : Type*} [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R B₁] [Module R B₂] (H₁ : HomAlgebra R B₁) (H₂ : HomAlgebra R B₂)
    (ρ₁ lam₁ : B₁ →ₗ[R] Module.End R B₂) (ρ₂ lam₂ : B₂ →ₗ[R] Module.End R B₁)
    (hmp1 : ∀ (x : B₁) (a b : B₂),
      (ρ₁ + lam₁) (H₁.plus.twist x) (H₂.plus.mul a b) +
        H₂.plus.mul ((ρ₁ + lam₁) x a) (H₂.plus.twist b) +
        H₂.plus.mul ((ρ₁ + lam₁) x b) (H₂.plus.twist a) +
        (ρ₁ + lam₁) ((ρ₂ + lam₂) a x) (H₂.plus.twist b) +
        (ρ₁ + lam₁) ((ρ₂ + lam₂) b x) (H₂.plus.twist a) = 0)
    (hm1 : ∀ (x : B₁) (a b : B₂), ρ₁ (H₁.twist x) (H₂.mul a b) =
      -ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b) - H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) -
        lam₁ (lam₂ b x) (H₂.twist a) - H₂.mul (H₂.twist a) (ρ₁ x b))
    (x : B₁) (a b : B₂) :
    lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) =
      -H₂.mul (H₂.twist a) (lam₁ x b) - H₂.mul (H₂.twist b) (lam₁ x a) -
        lam₁ (ρ₂ a x) (H₂.twist b) - lam₁ (ρ₂ b x) (H₂.twist a) := by
  have e1 := hm1 x a b; have e1' := hm1 x b a; have h1 := hmp1 x a b
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero] at e1 e1'
  have hzero :
      lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) + H₂.mul (H₂.twist a) (lam₁ x b) +
          H₂.mul (H₂.twist b) (lam₁ x a) + lam₁ (ρ₂ a x) (H₂.twist b) +
          lam₁ (ρ₂ b x) (H₂.twist a) = 0 := by
    have heq :
        lam₁ (H₁.twist x) (H₂.mul a b + H₂.mul b a) + H₂.mul (H₂.twist a) (lam₁ x b) +
            H₂.mul (H₂.twist b) (lam₁ x a) + lam₁ (ρ₂ a x) (H₂.twist b) +
            lam₁ (ρ₂ b x) (H₂.twist a) =
          ((ρ₁ + lam₁) (H₁.plus.twist x) (H₂.plus.mul a b) +
              H₂.plus.mul ((ρ₁ + lam₁) x a) (H₂.plus.twist b) +
              H₂.plus.mul ((ρ₁ + lam₁) x b) (H₂.plus.twist a) +
              (ρ₁ + lam₁) ((ρ₂ + lam₂) a x) (H₂.plus.twist b) +
              (ρ₁ + lam₁) ((ρ₂ + lam₂) b x) (H₂.plus.twist a)) -
            (ρ₁ (H₁.twist x) (H₂.mul a b) + H₂.mul (H₂.twist a) (ρ₁ x b) +
              lam₁ (lam₂ b x) (H₂.twist a) + H₂.mul (ρ₁ x a + lam₁ x a) (H₂.twist b) +
              ρ₁ (ρ₂ a x + lam₂ a x) (H₂.twist b)) -
            (ρ₁ (H₁.twist x) (H₂.mul b a) + H₂.mul (H₂.twist b) (ρ₁ x a) +
              lam₁ (lam₂ a x) (H₂.twist b) + H₂.mul (ρ₁ x b + lam₁ x b) (H₂.twist a) +
              ρ₁ (ρ₂ b x + lam₂ b x) (H₂.twist a)) := by
      simp only [HomAlgebra.plus_twist, HomAlgebra.plus_mul_apply, LinearMap.add_apply, map_add]
      abel
    rw [heq, h1, e1, e1', sub_zero, sub_zero]
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hzero]
  abel

/-- Unconditional sub-adjacent passage (`←` direction of the dual matched-pair Proposition at
`main.tex`, lines 991–997): any left Hom-pre-Jacobi–Jordan matched pair of the coadjoint form
`(H, H', Ls + Rs, -Rs, Ls' + Rs', -Rs')` induces the sub-adjacent Hom-Jacobi–Jordan matched pair
`(H.plus, H'.plus, Ls, Ls')`. -/
theorem isHomPreJJMatchedPair_coadjoint_toSubAdjacent {H : HomAlgebra R A}
    {H' : HomAlgebra R (Module.Dual R A)} (e : A ≃ₗ[R] A)
    (hmp : IsHomPreJJMatchedPair H H'
      (dualAction H H.mul e.symm.toLinearMap +
        dualAction H H.mul.flip e.symm.toLinearMap)
      (-dualAction H H.mul.flip e.symm.toLinearMap)
      (dualPullbackAction e H' H'.mul + dualPullbackAction e H' H'.mul.flip)
      (-dualPullbackAction e H' H'.mul.flip)) :
    IsHomJJMatchedPair H.plus H'.plus
      (dualAction H H.mul e.symm.toLinearMap)
      (dualPullbackAction e H' H'.mul) := by
  simpa only [add_neg_cancel_right] using hmp.toSubAdjacent

/-- Dual matched-pair Proposition (`main.tex`, lines 991–997): for left Hom-pre-Jacobi–Jordan
algebras `H` on `A` (`H.twist = e.toLinearMap`) and `H'` on `Module.Dual R A`
(`H'.twist = e.symm.toLinearMap.dualMap`) over a reflexive module `[Module.IsReflexive R A]`,
`(H.plus, H'.plus, Ls, Ls')` is a Hom-Jacobi–Jordan matched pair if and only if
`(H, H', Ls + Rs, -Rs, Ls' + Rs', -Rs')` is a left Hom-pre-Jacobi–Jordan matched pair. -/
theorem isHomPreJJMatchedPair_coadjoint_iff {H : HomAlgebra R A}
    {H' : HomAlgebra R (Module.Dual R A)} {e : A ≃ₗ[R] A}
    (hH : IsLeftHomPreJacobiJordan H) (hH' : IsLeftHomPreJacobiJordan H')
    (he : H.twist = e.toLinearMap) (he' : H'.twist = e.symm.toLinearMap.dualMap) :
    IsHomJJMatchedPair H.plus H'.plus
        (dualAction H H.mul e.symm.toLinearMap)
        (dualPullbackAction e H' H'.mul) ↔
      IsHomPreJJMatchedPair H H'
        (dualAction H H.mul e.symm.toLinearMap +
          dualAction H H.mul.flip e.symm.toLinearMap)
        (-dualAction H H.mul.flip e.symm.toLinearMap)
        (dualPullbackAction e H' H'.mul + dualPullbackAction e H' H'.mul.flip)
        (-dualPullbackAction e H' H'.mul.flip) := by
  refine ⟨fun hjj ↦ ?_, fun hmp ↦ isHomPreJJMatchedPair_coadjoint_toSubAdjacent e hmp⟩
  obtain ⟨_, _, _, _, hmp1, hmp2⟩ := isHomJJMatchedPair_iff.mp hjj
  have hcoadj1 :
      IsHomPreJJRepr H H'.toHomModule
        (dualAction H H.mul e.symm.toLinearMap +
          dualAction H H.mul.flip e.symm.toLinearMap)
        (-dualAction H H.mul.flip e.symm.toLinearMap) := by
    have htw : H'.toHomModule = dualTwistHomModule e.symm.toLinearMap :=
      HomModule.ext (he'.trans (dualTwistHomModule_def e.symm.toLinearMap).symm)
    rw [htw]
    exact hH.isHomPreJJRepr_coadjoint he
  have hcoadj2 := IsHomPreJJRepr.dualPullback he he' hH'
  have hm1 := coadjoint_mppHJJ1_of_mpHJJ2 he he' hmp2
  have hm3 := coadjoint_mppHJJ3_of_mpHJJ1 he he' hmp1
  have hm2 := mppHJJ2_of_mpHJJ1_sub H H'
    (dualAction H H.mul e.symm.toLinearMap + dualAction H H.mul.flip e.symm.toLinearMap)
    (-dualAction H H.mul.flip e.symm.toLinearMap)
    (dualPullbackAction e H' H'.mul + dualPullbackAction e H' H'.mul.flip)
    (-dualPullbackAction e H' H'.mul.flip)
    (by simpa only [add_neg_cancel_right] using hmp1) hm1
  have hm4 := mppHJJ2_of_mpHJJ1_sub H' H
    (dualPullbackAction e H' H'.mul + dualPullbackAction e H' H'.mul.flip)
    (-dualPullbackAction e H' H'.mul.flip)
    (dualAction H H.mul e.symm.toLinearMap + dualAction H H.mul.flip e.symm.toLinearMap)
    (-dualAction H H.mul.flip e.symm.toLinearMap)
    (by simpa only [add_neg_cancel_right] using hmp2) hm3
  exact isHomPreJJMatchedPair_iff.mpr ⟨hH, hH', hcoadj1, hcoadj2, hm1, hm2, hm3, hm4⟩

end DualMatchedPair

/-! ### 3. Concrete non-vacuity witnesses -/

section Witness

/-- Concrete non-vacuity witness on `H = leftPreJJHomAlg` (`ℚ × ℚ × ℚ × ℚ`,
`e = leftPreJJTwistEquiv`) with zero `H'` (`mul := 0`, `twist := e.symm.toLinearMap.dualMap`):
both `H` and `H'` are left Hom-pre-Jacobi–Jordan, both `IsHomJJMatchedPair` and
`IsHomPreJJMatchedPair` hold, and `Ls ≠ 0 ∧ Rs ≠ 0`. -/
theorem leftPreJJ_coadjoint_matchedPair_witness :
    let H := leftPreJJHomAlg
    let e := leftPreJJTwistEquiv
    let H' : HomAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ × ℚ × ℚ)) :=
      { twist := e.symm.toLinearMap.dualMap, mul := 0, map_mul' := fun _ _ ↦ by simp }
    let Ls := dualAction H H.mul e.symm.toLinearMap
    let Rs := dualAction H H.mul.flip e.symm.toLinearMap
    let Ls' := dualPullbackAction e H' H'.mul
    let Rs' := dualPullbackAction e H' H'.mul.flip
    Nontrivial (ℚ × ℚ × ℚ × ℚ) ∧ IsLeftHomPreJacobiJordan H ∧ IsLeftHomPreJacobiJordan H' ∧
      IsHomJJMatchedPair H.plus H'.plus Ls Ls' ∧
      IsHomPreJJMatchedPair H H' (Ls + Rs) (-Rs) (Ls' + Rs') (-Rs') ∧
      Ls' = 0 ∧ Rs' = 0 ∧ Ls ≠ 0 ∧ Rs ≠ 0 := by
  have hH : IsLeftHomPreJacobiJordan leftPreJJHomAlg := leftPreJJ_witness.2.1
  let H' : HomAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ × ℚ × ℚ)) :=
    { twist := leftPreJJTwistEquiv.symm.toLinearMap.dualMap
      mul := 0, map_mul' := fun _ _ ↦ by simp }
  have hH' : IsLeftHomPreJacobiJordan H' := by
    rw [isLeftHomPreJacobiJordan_iff]; intro ξ η ζ; simp [antiHomAssociator_apply, H']
  have hLs' : dualPullbackAction leftPreJJTwistEquiv H' H'.mul = 0 :=
    LinearMap.ext₂ fun _ _ ↦ (Module.evalEquiv ℚ (ℚ × ℚ × ℚ × ℚ)).injective
      (LinearMap.ext fun _ ↦ by simp [H', Module.evalEquiv_apply])
  have hRs' : dualPullbackAction leftPreJJTwistEquiv H' H'.mul.flip = 0 :=
    LinearMap.ext₂ fun _ _ ↦ (Module.evalEquiv ℚ (ℚ × ℚ × ℚ × ℚ)).injective
      (LinearMap.ext fun _ ↦ by simp [H', Module.evalEquiv_apply])
  have hrep1 :
      IsHomJJRepr leftPreJJHomAlg.plus H'.toHomModule
        (dualAction leftPreJJHomAlg leftPreJJHomAlg.mul
          leftPreJJTwistEquiv.symm.toLinearMap) := by
    refine isHomJJRepr_iff_pointwise.mpr
      ⟨fun x ξ ↦ LinearMap.ext fun u ↦ ?_, fun x y ξ ↦ LinearMap.ext fun u ↦ ?_⟩
    · simp only [HomAlgebra.plus_twist, H', dualAction_apply_apply, LinearMap.dualMap_apply,
        LinearEquiv.coe_coe, leftPreJJHomAlg_twist_apply, leftPreJJHomAlg_mul_apply,
        leftPreJJTwistEquiv_symm_apply, leftPreJJTwist_apply, leftPreJJMul_apply]
      congr 1; ext <;> simp <;> ring
    · have hz1 :
          leftPreJJTwistEquiv.symm (leftPreJJTwistEquiv.symm
            (leftPreJJMul (leftPreJJTwist (leftPreJJMul x y + leftPreJJMul y x)) u)) = 0 := by
        ext <;>
          (simp only [leftPreJJMul_apply, Prod.mk_add_mk, leftPreJJTwist_apply,
            leftPreJJTwistEquiv_symm_apply, Prod.fst_zero, Prod.snd_zero]; ring)
      have hz_nest : ∀ a b c : ℚ × ℚ × ℚ × ℚ,
          leftPreJJTwistEquiv.symm (leftPreJJTwistEquiv.symm
            (leftPreJJMul a (leftPreJJTwistEquiv.symm (leftPreJJTwistEquiv.symm
              (leftPreJJMul b c))))) = 0 := fun _ _ _ ↦ by ext <;> simp
      simp only [HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist, dualAction_apply_apply,
        LinearEquiv.coe_coe, LinearMap.sub_apply, LinearMap.neg_apply,
        leftPreJJHomAlg_twist_apply, leftPreJJHomAlg_mul_apply]
      rw [hz1, hz_nest, hz_nest, map_zero, map_zero, neg_zero, sub_zero]
  have hrep2 :
      IsHomJJRepr H'.plus leftPreJJHomAlg.toHomModule
        (dualPullbackAction leftPreJJTwistEquiv H' H'.mul) := by
    rw [hLs']; exact isHomJJRepr_iff_pointwise.mpr ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have hjj :
      IsHomJJMatchedPair leftPreJJHomAlg.plus H'.plus
        (dualAction leftPreJJHomAlg leftPreJJHomAlg.mul leftPreJJTwistEquiv.symm.toLinearMap)
        (dualPullbackAction leftPreJJTwistEquiv H' H'.mul) := by
    refine isHomJJMatchedPair_iff.mpr
      ⟨hH.plus_isHomJacobiJordan, hH'.plus_isHomJacobiJordan, hrep1, hrep2,
        fun x ξ η ↦ ?_, fun ξ x y ↦ ?_⟩
    · rw [hLs']; simp [H', HomAlgebra.plus_mul_apply]
    · rw [hLs']; simp
  have hpre := (isHomPreJJMatchedPair_coadjoint_iff hH hH' rfl rfl).mp hjj
  let φ₂ : Module.Dual ℚ (ℚ × ℚ × ℚ × ℚ) :=
    { toFun := fun v ↦ v.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hLs_ne :
      dualAction leftPreJJHomAlg leftPreJJHomAlg.mul
        leftPreJJTwistEquiv.symm.toLinearMap ≠ 0 := fun h0 ↦ by
    have hval := DFunLike.congr_fun
      (DFunLike.congr_fun (DFunLike.congr_fun h0 (1, 0, 0, 0)) φ₂) (0, 1, 0, 0)
    simp [φ₂] at hval
  have hRs_ne :
      dualAction leftPreJJHomAlg leftPreJJHomAlg.mul.flip
        leftPreJJTwistEquiv.symm.toLinearMap ≠ 0 := fun h0 ↦ by
    have hval := DFunLike.congr_fun
      (DFunLike.congr_fun (DFunLike.congr_fun h0 (0, 1, 0, 0)) φ₂) (1, 0, 0, 0)
    simp [φ₂] at hval
  exact ⟨inferInstance, hH, hH', hjj, hpre, hLs', hRs', hLs_ne, hRs_ne⟩

/-- Nontrivial concrete witness on `A = ℚ × ℚ × ℚ` and `Module.Dual ℚ (ℚ × ℚ × ℚ)` where
**both** `H.mul` and `H'.mul` are nonzero and non-commutative, `H.twist ≠ LinearMap.id`,
**all four** actions `Ls`, `Rs`, `Ls'`, `Rs'` are nonzero, and both `IsHomJJMatchedPair` on
`(H.plus, H'.plus, Ls, Ls')` and `IsHomPreJJMatchedPair` on
`(H, H', Ls + Rs, -Rs, Ls' + Rs', -Rs')` hold simultaneously. -/
theorem dualPair_coadjoint_matchedPair_witness :
    ∃ (H : HomAlgebra ℚ (ℚ × ℚ × ℚ)) (H' : HomAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ × ℚ)))
      (e : (ℚ × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ × ℚ)),
      let Ls := dualAction H H.mul e.symm.toLinearMap
      let Rs := dualAction H H.mul.flip e.symm.toLinearMap
      let Ls' := dualPullbackAction e H' H'.mul
      let Rs' := dualPullbackAction e H' H'.mul.flip
      Nontrivial (ℚ × ℚ × ℚ) ∧ H.twist = e.toLinearMap ∧
        H'.twist = e.symm.toLinearMap.dualMap ∧ H.twist ≠ LinearMap.id ∧
        IsLeftHomPreJacobiJordan H ∧ IsLeftHomPreJacobiJordan H' ∧
        (∃ x y : ℚ × ℚ × ℚ, H.mul x y ≠ H.mul y x) ∧
        (∃ ξ η : Module.Dual ℚ (ℚ × ℚ × ℚ), H'.mul ξ η ≠ H'.mul η ξ) ∧
        H.mul ≠ 0 ∧ H'.mul ≠ 0 ∧ Ls ≠ 0 ∧ Rs ≠ 0 ∧ Ls' ≠ 0 ∧ Rs' ≠ 0 ∧
        IsHomJJMatchedPair H.plus H'.plus Ls Ls' ∧
        IsHomPreJJMatchedPair H H' (Ls + Rs) (-Rs) (Ls' + Rs') (-Rs') := by
  let e : (ℚ × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ × ℚ) :=
    { toFun := fun x ↦ (2 * x.1, -2 * x.2.1, -x.2.2)
      invFun := fun x ↦ (x.1 / 2, -x.2.1 / 2, -x.2.2)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> dsimp <;> ring
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  let μA : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (0, x.2.2 * y.1, 0)
          map_add' := fun _ _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }
  let H : HomAlgebra ℚ (ℚ × ℚ × ℚ) :=
    { twist := e.toLinearMap, mul := μA, map_mul' := fun _ _ ↦ by ext <;> simp [e, μA]; ring }
  let ε₀ : Module.Dual ℚ (ℚ × ℚ × ℚ) :=
    { toFun := fun w ↦ w.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ε₁ : Module.Dual ℚ (ℚ × ℚ × ℚ) :=
    { toFun := fun w ↦ w.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ε₂ : Module.Dual ℚ (ℚ × ℚ × ℚ) :=
    { toFun := fun w ↦ w.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let μD : Module.Dual ℚ (ℚ × ℚ × ℚ) →ₗ[ℚ]
      Module.Dual ℚ (ℚ × ℚ × ℚ) →ₗ[ℚ] Module.Dual ℚ (ℚ × ℚ × ℚ) :=
    { toFun := fun ξ ↦
        { toFun := fun η ↦ (ξ (0, 0, 1) * η (0, 1, 0)) • ε₀
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add, add_mul]
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_left_comm, mul_assoc] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }
  let H' : HomAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ × ℚ)) :=
    { twist := e.symm.toLinearMap.dualMap, mul := μD
      map_mul' := fun ξ η ↦ LinearMap.ext fun w ↦ by
        have h1 : (e.symm (0, 1, 0) : ℚ × ℚ × ℚ) = (-(1 / 2 : ℚ)) • (0, 1, 0) := by
          ext <;> simp [e]; ring
        have h2 : (e.symm (0, 0, 1) : ℚ × ℚ × ℚ) = (-1 : ℚ) • (0, 0, 1) := by ext <;> simp [e]
        have hew : (e.symm w).1 = w.1 / 2 := rfl
        simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe, μD, ε₀, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, hew, h1, h2, map_smul]; ring }
  have hH : IsLeftHomPreJacobiJordan H := by
    rw [isLeftHomPreJacobiJordan_iff]
    intro x y z; ext <;> simp [antiHomAssociator_apply, H, μA, e]
  have hH' : IsLeftHomPreJacobiJordan H' := by
    rw [isLeftHomPreJacobiJordan_iff]
    intro ξ η ζ; refine LinearMap.ext fun _ ↦ ?_; simp [antiHomAssociator_apply, H', μD, ε₀]
  let Ls := dualAction H H.mul e.symm.toLinearMap
  let Rs := dualAction H H.mul.flip e.symm.toLinearMap
  let Ls' := dualPullbackAction e H' H'.mul
  let Rs' := dualPullbackAction e H' H'.mul.flip
  have hLs_eq : ∀ (x : ℚ × ℚ × ℚ) (ξ : Module.Dual ℚ (ℚ × ℚ × ℚ)),
      Ls x ξ = (-(x.2.2 * ξ (0, 1, 0) / 4)) • ε₀ := fun x ξ ↦ LinearMap.ext fun y ↦ by
    have hmul : e.symm (e.symm (H.mul (H.twist x) y)) = (-(x.2.2 * y.1 / 4)) • (0, 1, 0) := by
      ext <;> simp [H, μA, e]; ring
    simp only [Ls, ε₀]; rw [dualAction_apply_apply]
    change ξ (e.symm (e.symm (H.mul (H.twist x) y))) = -(x.2.2 * ξ (0, 1, 0) / 4) * y.1
    rw [hmul, map_smul, smul_eq_mul]; ring
  have hLs'_eq : ∀ (ξ : Module.Dual ℚ (ℚ × ℚ × ℚ)) (x : ℚ × ℚ × ℚ),
      Ls' ξ x = (-4 * ξ (0, 0, 1) * x.1) • (0, 1, 0) := fun ξ x ↦ by
    apply (Module.evalEquiv ℚ (ℚ × ℚ × ℚ)).injective; ext η
    rw [Module.evalEquiv_apply, Module.Dual.eval_apply, dual_dualPullbackAction_apply,
      Module.evalEquiv_apply, Module.Dual.eval_apply]
    have he2 : (e.symm (0, 0, 1) : ℚ × ℚ × ℚ) = (-1 : ℚ) • (0, 0, 1) := by ext <;> simp [e]
    have hee : (e (e x)).1 = 4 * x.1 := by change 2 * (2 * x.1) = 4 * x.1; ring
    simp only [H', μD, LinearMap.dualMap_apply, LinearEquiv.coe_coe, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, ε₀, he2, map_smul, hee]; ring
  have hrep1 : IsHomJJRepr H.plus H'.toHomModule Ls := by
    refine isHomJJRepr_iff_pointwise.mpr
      ⟨fun x ξ ↦ LinearMap.ext fun u ↦ ?_, fun x y ξ ↦ LinearMap.ext fun u ↦ ?_⟩
    · simp only [HomAlgebra.plus_twist, H', LinearMap.dualMap_apply, LinearEquiv.coe_coe,
        hLs_eq, LinearMap.smul_apply, smul_eq_mul]
      have he1 : (e.symm (0, 1, 0) : ℚ × ℚ × ℚ) = (-(1 / 2 : ℚ)) • (0, 1, 0) := by
        ext <;> simp [e]; ring
      have heu : (e.symm u).1 = u.1 / 2 := rfl
      have hHu : (H.twist x).2.2 = -x.2.2 := rfl
      simp only [ε₀, LinearMap.coe_mk, AddHom.coe_mk, map_smul, he1, heu, hHu, smul_eq_mul]; ring
    · have h0 : (H.plus.mul x y).2.2 = 0 := by simp [H, μA]
      have hε0 : ε₀ (0, 1, 0) = 0 := rfl
      simp only [HomAlgebra.plus_twist, hLs_eq, h0, zero_mul, zero_div, neg_zero, zero_smul,
        H', LinearMap.dualMap_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, smul_eq_mul,
        ε₀, hε0, mul_zero]; simp
  have hrep2 : IsHomJJRepr H'.plus H.toHomModule Ls' := by
    refine isHomJJRepr_iff_pointwise.mpr ⟨fun ξ x ↦ ?_, fun ξ η x ↦ ?_⟩
    · have htw2 : H'.twist ξ (0, 0, 1) = -ξ (0, 0, 1) := by
        have he2 : (e.symm (0, 0, 1) : ℚ × ℚ × ℚ) = (-1 : ℚ) • (0, 0, 1) := by ext <;> simp [e]
        change ξ (e.symm (0, 0, 1)) = -ξ (0, 0, 1); rw [he2, map_smul, smul_eq_mul]; ring
      simp only [HomAlgebra.plus_twist, H, LinearEquiv.coe_coe, hLs'_eq, htw2]
      ext <;> simp [e]; ring
    · have h0 : (H'.plus.mul ξ η) (0, 0, 1) = 0 := by simp [H', μD, ε₀]
      simp only [HomAlgebra.plus_twist, hLs'_eq, h0, mul_zero, zero_mul, zero_smul, H, e]
      ext <;> simp
  have hjj : IsHomJJMatchedPair H.plus H'.plus Ls Ls' := by
    refine isHomJJMatchedPair_iff.mpr
      ⟨hH.plus_isHomJacobiJordan, hH'.plus_isHomJacobiJordan, hrep1, hrep2,
        fun x ξ η ↦ ?_, fun ξ x y ↦ ?_⟩
    · refine LinearMap.ext fun _ ↦ ?_; have hε01 : ε₀ (0, 1, 0) = 0 := rfl
      simp only [HomAlgebra.plus_twist, HomAlgebra.plus_mul_apply, LinearMap.add_apply, hLs_eq,
        hLs'_eq, H', μD, H, e, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.dualMap_apply, LinearEquiv.coe_coe]; simp [ε₀, hε01]
    · simp only [HomAlgebra.plus_twist, HomAlgebra.plus_mul_apply, hLs'_eq, hLs_eq,
        H, μA, e, LinearMap.smul_apply, smul_eq_mul, ε₀, LinearMap.coe_mk, AddHom.coe_mk]
      ext <;> simp
  have hpre := (isHomPreJJMatchedPair_coadjoint_iff hH hH' rfl rfl).mp hjj
  refine ⟨H, H', e, inferInstance, rfl, rfl, fun htw ↦ ?_, hH, hH',
      ⟨(0, 0, 1), (1, 0, 0), fun h ↦ ?_⟩, ⟨ε₂, ε₁, fun h ↦ ?_⟩,
      fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, hjj, hpre⟩
  · have h0 := congrArg Prod.fst (DFunLike.congr_fun htw (1, 0, 0)); simp [H, e] at h0
  · have h1 := congrArg (fun w : ℚ × ℚ × ℚ ↦ w.2.1) h; simp [H, μA] at h1
  · have h0 := DFunLike.congr_fun h (1, 0, 0); simp [H', μD, ε₀, ε₁, ε₂] at h0
  · have h1 := congrArg (fun w : ℚ × ℚ × ℚ ↦ w.2.1)
      (DFunLike.congr_fun (DFunLike.congr_fun h (0, 0, 1)) (1, 0, 0)); simp [H, μA] at h1
  · have h0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h ε₂) ε₁) (1, 0, 0)
    simp [H', μD, ε₀, ε₁, ε₂] at h0
  · have h0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h (0, 0, 1)) ε₁)
      (1, 0, 0); simp [H, μA, e, ε₁] at h0
  · have h2 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0, 0)) ε₁)
      (0, 0, 1)
    have hmul : e.symm (e.symm (H.mul (0, 0, 1) (H.twist (1, 0, 0)))) = (0, 1 / 2, 0) := by
      ext <;> simp [H, μA, e]
    simp [dualAction_apply_apply, hmul, ε₁] at h2
  · have hh := DFunLike.congr_fun (DFunLike.congr_fun h ε₂) (1, 0, 0)
    have h1 : (Ls' ε₂ (1, 0, 0)).2.1 = 0 := congrArg (fun w : ℚ × ℚ × ℚ ↦ w.2.1) hh
    rw [hLs'_eq] at h1; simp [ε₂] at h1
  · have hh := DFunLike.congr_fun (DFunLike.congr_fun h ε₁) (1, 0, 0)
    have h2 : ε₂ (dualPullbackAction e H' H'.mul.flip ε₁ (1, 0, 0)) = 0 := by rw [hh]; simp
    rw [dual_dualPullbackAction_apply] at h2
    simp only [H', μD, LinearMap.flip_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, ε₀, ε₁, ε₂, e] at h2
    norm_num at h2

end Witness

end Papers.arxiv_2105_14650
