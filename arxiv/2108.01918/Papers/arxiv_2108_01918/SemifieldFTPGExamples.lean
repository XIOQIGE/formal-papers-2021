module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Kumar Tewari, "Fundamental Theorem of
   Projective Geometry over Semirings", arXiv:2108.01918, https://arxiv.org/abs/2108.01918.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.LinearAlgebra.Projectivization.Semifield
public import PaperLib.Probability.Possibility.TropicalSemifield
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2108_01918.SemifieldFTPG
public import Papers.arxiv_2108_01918.SemiringLinearAlgebra
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.Integral

/-!
# Tropical Projective Plane Example and Section 3 Errata Counterexamples

This module complements `Papers.arxiv_2108_01918.SemifieldFTPG` by formalizing the concrete
tropical projective plane example and the three Section 3 errata counterexamples for Ayush Kumar
Tewari, *Fundamental Theorem of Projective Geometry over Semirings* (`arXiv:2108.01918`):

* **Example $\mathbb{TP}^2$ and componentwise $-\log$**: `negLogPiEquiv` (componentwise bijection
  `(Fin d → NNReal) ≃ (Fin d → MinTropical (WithTop ℝ))`), `negLogPiEquiv_single_one` showing
  `e_k ↦ e_k^trop`, and the induced bijection `negLogProjectivizationEquiv` on semifield
  projectivizations.
* **Erratum 1 (non-semifield linear semirings)**: For any discrete valuation ring `R` (instantiated
  on `TwoLocalizedInt := Localization.AtPrime (Ideal.span {(2 : ℤ)})`), both `R` and
  `FractionRing R` satisfy `IsLinearSemiring`, `IsEmpty (R ≃+* FractionRing R)`, the nonzero-scalar
  quotient `NonzeroScalarProjectivization R (Fin n → R)` is bijectively collinearity-preserving
  equivalent to `SemifieldProjectivization (FractionRing R) (Fin n → FractionRing R)`, and `Rⁿ`
  admits strictly nested rank-1 free submodules `⟨π • e₀⟩ < ⟨e₀⟩`.
* **Erratum 2 (kernel of `π'(V) → Aut(ℙ(V))`)**: Over `MaxTropical (WithBot ℝ)` in rank `3`, the
  componentwise lift `maxTropicalScaleTwoAut` of the nontrivial semiring automorphism `x ↦ 2 * x`
  induces a non-identity collineation (`erratum2_maxTropicalScaleTwoAut_ne_one`).
* **Erratum 3 (`Aut(𝕋ℙ²)` strictly larger than `S₃`)**: Diagonal coordinate scalings
  `diagFirstAut` embed `(MaxTropical (WithBot ℝ))ˣ` injectively into the subgroup of
  `SemifieldCollineationAut` fixing all three coordinate basis points (`erratum3_fixes_basis_ne_one`
  and `diagFirstCollineation_injective`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.arxiv_2108_01918

open Projectivization (SemifieldProjectivization)
open Projectivization.SemifieldProjectivization

/-! ### Section 3 Example: `𝕋ℙ²` and Componentwise `-log` Bijection -/

section TropicalPlaneExample

/-- The componentwise `-log` bijection `(Fin d → NNReal) ≃ (Fin d → MinTropical (WithTop ℝ))`
built from `ProbabilityTheory.nnrealMulEquivMinTropical`. -/
noncomputable def negLogPiEquiv (d : ℕ) :
    (Fin d → NNReal) ≃ (Fin d → MinTropical (WithTop ℝ)) :=
  Equiv.piCongrRight fun _ ↦ ProbabilityTheory.nnrealMulEquivMinTropical.toEquiv

/-- Definitional unfolding of `negLogPiEquiv`. -/
theorem negLogPiEquiv_def (d : ℕ) :
    negLogPiEquiv d =
      Equiv.piCongrRight fun _ ↦ ProbabilityTheory.nnrealMulEquivMinTropical.toEquiv := by rfl

/-- Coordinatewise evaluation of `negLogPiEquiv`. -/
@[simp] theorem negLogPiEquiv_apply (d : ℕ) (v : Fin d → NNReal) (i : Fin d) :
    negLogPiEquiv d v i = ProbabilityTheory.nnrealMulEquivMinTropical (v i) := by rfl

/-- Coordinatewise evaluation of `(negLogPiEquiv d).symm`. -/
@[simp] theorem negLogPiEquiv_symm_apply (d : ℕ)
    (w : Fin d → MinTropical (WithTop ℝ)) (i : Fin d) :
    (negLogPiEquiv d).symm w i = ProbabilityTheory.nnrealMulEquivMinTropical.symm (w i) := by rfl

/-- `negLogPiEquiv` maps `0` to `0` (the vector `(∞, …, ∞)` in `MinTropical (WithTop ℝ)`). -/
@[simp] theorem negLogPiEquiv_zero (d : ℕ) : negLogPiEquiv d 0 = 0 := by
  ext i
  rw [negLogPiEquiv_apply, Pi.zero_apply, ProbabilityTheory.nnrealMulEquivMinTropical_apply]
  change ProbabilityTheory.nnrealToMinTropical 0 = 0
  rw [show ProbabilityTheory.nnrealToMinTropical 0 =
    MinTropical.trop (ProbabilityTheory.maslovCostVal 0) from rfl]
  simp

/-- `negLogPiEquiv` is equivariant with respect to scalar multiplication via
`nnrealMulEquivMinTropical`. -/
theorem negLogPiEquiv_smul (d : ℕ) (c : NNReal) (v : Fin d → NNReal) :
    negLogPiEquiv d (c • v) =
      ProbabilityTheory.nnrealMulEquivMinTropical c • negLogPiEquiv d v := by
  ext i
  simp only [negLogPiEquiv_apply, Pi.smul_apply, smul_eq_mul, map_mul]

/-- Under componentwise `-log`, the standard basis vector `e_k = (0, …, 0, 1, 0, …, 0)` maps to the
tropical standard basis vector `e_k^trop = (∞, …, ∞, 0, ∞, …, ∞)`, i.e., `Pi.single k 1` in
`Fin d → MinTropical (WithTop ℝ)`. -/
theorem negLogPiEquiv_single_one (d : ℕ) (k : Fin d) :
    negLogPiEquiv d (Pi.single k (1 : NNReal)) =
      Pi.single k (1 : MinTropical (WithTop ℝ)) := by
  ext i
  rw [negLogPiEquiv_apply]
  by_cases hik : i = k
  · subst hik
    simp only [Pi.single_eq_same, map_one]
  · simp only [Pi.single_eq_of_ne hik]
    have h0 := congrFun (negLogPiEquiv_zero d) i
    simpa [negLogPiEquiv_apply] using h0

/-- Coordinate check in `WithTop ℝ` for `negLogPiEquiv_single_one`: the `k`-th slot is `0` and
every other slot is `⊤` (`∞`). -/
theorem negLogPiEquiv_single_one_untrop (d : ℕ) (k i : Fin d) :
    MinTropical.untrop (negLogPiEquiv d (Pi.single k (1 : NNReal)) i) =
      if i = k then (0 : WithTop ℝ) else ⊤ := by
  rw [negLogPiEquiv_single_one]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- The componentwise `-log` bijection descends to a bijection between the nonnegative real
projective simplex `SemifieldProjectivization NNReal (Fin d → NNReal)` and tropical projective
space `SemifieldProjectivization (MinTropical (WithTop ℝ)) (Fin d → MinTropical (WithTop ℝ))`. -/
noncomputable def negLogProjectivizationEquiv (d : ℕ) :
    SemifieldProjectivization NNReal (Fin d → NNReal) ≃
      SemifieldProjectivization (MinTropical (WithTop ℝ)) (Fin d → MinTropical (WithTop ℝ)) := by
  have hne : ∀ v : Fin d → NNReal, v ≠ 0 → negLogPiEquiv d v ≠ 0 := fun v hv h0 ↦
    hv ((negLogPiEquiv d).injective (h0.trans (negLogPiEquiv_zero d).symm))
  have hne' : ∀ w : Fin d → MinTropical (WithTop ℝ), w ≠ 0 → (negLogPiEquiv d).symm w ≠ 0 :=
    fun w hw h0 ↦ hw (by
      have := congrArg (negLogPiEquiv d) h0
      simpa [negLogPiEquiv_zero] using this)
  refine
    { toFun := fun p ↦ SemifieldProjectivization.lift
        (fun v ↦ mk (MinTropical (WithTop ℝ)) (negLogPiEquiv d v.1) (hne v.1 v.2))
        (fun v w t hvw ↦ ?_) p
      invFun := fun q ↦ SemifieldProjectivization.lift
        (fun w ↦ mk NNReal ((negLogPiEquiv d).symm w.1) (hne' w.1 w.2))
        (fun w₁ w₂ t hw ↦ ?_) q
      left_inv := fun p ↦ ?_
      right_inv := fun q ↦ ?_ }
  · refine (mk_eq_mk_iff' _ _ _ _).2 ⟨ProbabilityTheory.nnrealMulEquivMinTropical (t : NNReal), ?_⟩
    rw [← negLogPiEquiv_smul, ← Units.smul_def, hvw]
  · refine (mk_eq_mk_iff' _ _ _ _).2
      ⟨ProbabilityTheory.nnrealMulEquivMinTropical.symm (t : MinTropical (WithTop ℝ)), ?_⟩
    apply (negLogPiEquiv d).injective
    rw [negLogPiEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, ← Units.smul_def, hw]
  · induction p using SemifieldProjectivization.ind with | h v hv =>
    simp only [SemifieldProjectivization.lift_mk]
    congr 1; exact (negLogPiEquiv d).symm_apply_apply v
  · induction q using SemifieldProjectivization.ind with | h w hw =>
    simp only [SemifieldProjectivization.lift_mk]
    congr 1; exact (negLogPiEquiv d).apply_symm_apply w

/-- Evaluation of `negLogProjectivizationEquiv` on a projective point `mk NNReal v hv`. -/
@[simp] theorem negLogProjectivizationEquiv_mk (d : ℕ) (v : Fin d → NNReal) (hv : v ≠ 0) :
    negLogProjectivizationEquiv d (mk NNReal v hv) =
      mk (MinTropical (WithTop ℝ)) (negLogPiEquiv d v)
        (fun h0 ↦ hv ((negLogPiEquiv d).injective (h0.trans (negLogPiEquiv_zero d).symm))) := by
  simp [negLogProjectivizationEquiv, SemifieldProjectivization.lift_mk]

end TropicalPlaneExample

/-! ### Section 3 Erratum 1: Non-Semifield Linear Semirings (DVR vs. Fraction Field) -/

section Erratum1NonSemifieldLinearSemiring

/-- Every discrete valuation ring is a linear semiring in the sense of Section 2
(`IsSemiLinearSemiring ∧ IsPrincipalIdealSemidomain`). -/
theorem isLinearSemiring_of_isDiscreteValuationRing (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : IsLinearSemiring R :=
  (isLinearSemiring_iff R).mpr
    ⟨(isSemiLinearSemiring_iff_isLocalRing R).2 inferInstance,
      (isPrincipalIdealSemidomain_iff R).mpr ⟨inferInstance, inferInstance⟩⟩

/-- Every field is a linear semiring. -/
theorem isLinearSemiring_of_field (K : Type*) [Field K] : IsLinearSemiring K :=
  (isLinearSemiring_iff K).mpr
    ⟨(isSemiLinearSemiring_iff_isLocalRing K).2 inferInstance,
      (isPrincipalIdealSemidomain_iff K).mpr ⟨inferInstance, inferInstance⟩⟩

/-- A discrete valuation ring `R` is never semiring-isomorphic to its fraction field
`FractionRing R`. -/
theorem isEmpty_ringEquiv_fractionRing_of_isDiscreteValuationRing (R : Type*) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] : IsEmpty (R ≃+* FractionRing R) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := R)
  have hne : e ϖ ≠ 0 := by
    intro h0; exact hϖ.ne_zero (e.injective (h0.trans (map_zero e).symm))
  have hunit : IsUnit (e ϖ) := isUnit_iff_ne_zero.mpr hne
  exact hϖ.not_isUnit (by simpa using hunit.map e.symm.toRingHom)

/-- The equivalence relation on `{v : Fin n → R // v ≠ 0}` over an integral domain `R` identifying
vectors proportional by nonzero scalars: `v ~ w ↔ ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a • v = b • w`. -/
def nonzeroScalarSetoid (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    Setoid {v : Fin n → R // v ≠ 0} where
  r v w := ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a • v.1 = b • w.1
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
      symm := fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.symm⟩
      trans := fun {u v w} ⟨a, b, ha, hb, hab⟩ ⟨c, d, hc, hd, hcd⟩ ↦
        ⟨c * a, b * d, mul_ne_zero hc ha, mul_ne_zero hb hd, by
          rw [mul_smul, hab, smul_comm c b, hcd, ← mul_smul]⟩ }

/-- The nonzero-scalar projective quotient `(Rⁿ \ {0}) / ~` of a free module over a domain `R`. -/
def NonzeroScalarProjectivization (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) : Type _ :=
  Quotient (nonzeroScalarSetoid R n)

/-- Quotient constructor for `NonzeroScalarProjectivization`. -/
def NonzeroScalarProjectivization.mk {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (v : Fin n → R) (hv : v ≠ 0) : NonzeroScalarProjectivization R n :=
  Quotient.mk (nonzeroScalarSetoid R n) ⟨v, hv⟩

/-- Equality characterization for `NonzeroScalarProjectivization.mk`. -/
@[simp] theorem NonzeroScalarProjectivization.mk_eq_mk_iff {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {v w : Fin n → R} (hv : v ≠ 0) (hw : w ≠ 0) :
    NonzeroScalarProjectivization.mk v hv = NonzeroScalarProjectivization.mk w hw ↔
      ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a • v = b • w :=
  Quotient.eq (r := nonzeroScalarSetoid R n)

private lemma nonzeroScalarCollinear_wd {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {u₁ u₂ u₃ v₁ v₂ v₃ : {v : Fin n → R // v ≠ 0}}
    (h₁ : (nonzeroScalarSetoid R n).r u₁ v₁) (h₂ : (nonzeroScalarSetoid R n).r u₂ v₂)
    (h₃ : (nonzeroScalarSetoid R n).r u₃ v₃) :
    (∃ c a b : R, c ≠ 0 ∧ c • u₁.1 = a • u₂.1 + b • u₃.1) =
      (∃ c a b : R, c ≠ 0 ∧ c • v₁.1 = a • v₂.1 + b • v₃.1) := by
  rcases h₁ with ⟨s₁, t₁, hs₁, ht₁, h₁⟩
  rcases h₂ with ⟨s₂, t₂, hs₂, ht₂, h₂⟩
  rcases h₃ with ⟨s₃, t₃, hs₃, ht₃, h₃⟩
  apply propext; constructor
  · rintro ⟨c, a, b, hc, heq⟩
    refine ⟨c * t₁ * s₂ * s₃, a * s₁ * t₂ * s₃, b * s₁ * s₂ * t₃,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc ht₁) hs₂) hs₃, ?_⟩
    ext k
    have hk := congrFun heq k
    have hk1 := congrFun h₁ k; have hk2 := congrFun h₂ k; have hk3 := congrFun h₃ k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk hk1 hk2 hk3 ⊢
    calc c * t₁ * s₂ * s₃ * v₁.1 k
        = c * s₂ * s₃ * (t₁ * v₁.1 k) := by ring
      _ = c * s₂ * s₃ * (s₁ * u₁.1 k) := by rw [← hk1]
      _ = s₁ * s₂ * s₃ * (c * u₁.1 k) := by ring
      _ = s₁ * s₂ * s₃ * (a * u₂.1 k + b * u₃.1 k) := by rw [hk]
      _ = a * s₁ * s₃ * (s₂ * u₂.1 k) + b * s₁ * s₂ * (s₃ * u₃.1 k) := by ring
      _ = a * s₁ * s₃ * (t₂ * v₂.1 k) + b * s₁ * s₂ * (t₃ * v₃.1 k) := by rw [hk2, hk3]
      _ = a * s₁ * t₂ * s₃ * v₂.1 k + b * s₁ * s₂ * t₃ * v₃.1 k := by ring
  · rintro ⟨c, a, b, hc, heq⟩
    refine ⟨c * s₁ * t₂ * t₃, a * t₁ * s₂ * t₃, b * t₁ * t₂ * s₃,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc hs₁) ht₂) ht₃, ?_⟩
    ext k
    have hk := congrFun heq k
    have hk1 := congrFun h₁ k; have hk2 := congrFun h₂ k; have hk3 := congrFun h₃ k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk hk1 hk2 hk3 ⊢
    calc c * s₁ * t₂ * t₃ * u₁.1 k
        = c * t₂ * t₃ * (s₁ * u₁.1 k) := by ring
      _ = c * t₂ * t₃ * (t₁ * v₁.1 k) := by rw [hk1]
      _ = t₁ * t₂ * t₃ * (c * v₁.1 k) := by ring
      _ = t₁ * t₂ * t₃ * (a * v₂.1 k + b * v₃.1 k) := by rw [hk]
      _ = a * t₁ * t₃ * (t₂ * v₂.1 k) + b * t₁ * t₂ * (t₃ * v₃.1 k) := by ring
      _ = a * t₁ * t₃ * (s₂ * u₂.1 k) + b * t₁ * t₂ * (s₃ * u₃.1 k) := by rw [← hk2, ← hk3]
      _ = a * t₁ * s₂ * t₃ * u₂.1 k + b * t₁ * t₂ * s₃ * u₃.1 k := by ring

/-- Collinearity on `NonzeroScalarProjectivization R n`: `p₁` lies in the rational line spanned by
`p₂` and `p₃` if some nonzero scalar multiple of a representative of `p₁` is an `R`-linear
combination of representatives of `p₂` and `p₃`. -/
def NonzeroScalarCollinear {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (p₁ p₂ p₃ : NonzeroScalarProjectivization R n) : Prop :=
  Quotient.liftOn p₁
    (fun v₁ ↦ Quotient.liftOn p₂
      (fun v₂ ↦ Quotient.liftOn p₃
        (fun v₃ ↦ ∃ c a b : R, c ≠ 0 ∧ c • v₁.1 = a • v₂.1 + b • v₃.1)
        (fun _ _ h₃ ↦ nonzeroScalarCollinear_wd ((nonzeroScalarSetoid R n).iseqv.refl v₁)
          ((nonzeroScalarSetoid R n).iseqv.refl v₂) h₃))
      (fun _ _ h₂ ↦ by
        induction p₃ using Quotient.ind with | _ v₃ =>
        exact nonzeroScalarCollinear_wd ((nonzeroScalarSetoid R n).iseqv.refl v₁) h₂
          ((nonzeroScalarSetoid R n).iseqv.refl v₃)))
    (fun _ _ h₁ ↦ by
      induction p₂ using Quotient.ind with | _ v₂ =>
      induction p₃ using Quotient.ind with | _ v₃ =>
      exact nonzeroScalarCollinear_wd h₁ ((nonzeroScalarSetoid R n).iseqv.refl v₂)
        ((nonzeroScalarSetoid R n).iseqv.refl v₃))

/-- Characterization of `NonzeroScalarCollinear` on representatives. -/
@[simp] theorem nonzeroScalarCollinear_mk_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {v₁ v₂ v₃ : Fin n → R} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) :
    NonzeroScalarCollinear (NonzeroScalarProjectivization.mk v₁ hv₁)
      (NonzeroScalarProjectivization.mk v₂ hv₂) (NonzeroScalarProjectivization.mk v₃ hv₃) ↔
      ∃ c a b : R, c ≠ 0 ∧ c • v₁ = a • v₂ + b • v₃ := by rfl

/-- The image of a nonzero vector in `Fin n → R` under `algebraMap R (FractionRing R)` is
nonzero. -/
theorem algebraMap_comp_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {v : Fin n → R} (hv : v ≠ 0) :
    (fun k ↦ algebraMap R (FractionRing R) (v k)) ≠ 0 := fun h0 ↦
  hv (funext fun k ↦ IsFractionRing.injective R (FractionRing R)
    (by simpa using congrFun h0 k))

private lemma exists_clear_denominators {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (u : Fin n → FractionRing R) :
    ∃ (d : R) (v : Fin n → R), d ≠ 0 ∧
      ∀ k : Fin n, algebraMap R (FractionRing R) d * u k = algebraMap R (FractionRing R) (v k) := by
  have hrep : ∀ k : Fin n, ∃ a : R, ∃ s : nonZeroDivisors R,
      algebraMap R (FractionRing R) (s : R) * u k = algebraMap R (FractionRing R) a := fun k ↦ by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) (u k)
    exact ⟨a, s, by rw [mul_comm]; exact hs⟩
  choose a s hs using hrep
  refine ⟨∏ j : Fin n, (s j : R), fun k ↦ a k * ∏ j ∈ Finset.univ.erase k, (s j : R), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun j _ ↦ nonZeroDivisors.ne_zero (s j).2
  · intro k
    have hprod : (∏ j : Fin n, (s j : R)) = (s k : R) * ∏ j ∈ Finset.univ.erase k, (s j : R) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (s j : R)) (Finset.mem_univ k)).symm
    rw [hprod, map_mul, mul_comm (algebraMap R (FractionRing R) (s k : R)), mul_assoc, hs k,
      ← map_mul, mul_comm]

/-- The canonical bijection `NonzeroScalarProjectivization R n ≃
SemifieldProjectivization (FractionRing R) (Fin n → FractionRing R)`. -/
noncomputable def nonzeroScalarProjectivizationEquivFractionRing (R : Type*) [CommRing R]
    [IsDomain R] (n : ℕ) :
    NonzeroScalarProjectivization R n ≃
      SemifieldProjectivization (FractionRing R) (Fin n → FractionRing R) := by
  let f : NonzeroScalarProjectivization R n →
      SemifieldProjectivization (FractionRing R) (Fin n → FractionRing R) :=
    Quotient.lift
      (fun v ↦ mk (FractionRing R) (fun k ↦ algebraMap R (FractionRing R) (v.1 k))
        (algebraMap_comp_ne_zero v.2))
      (fun v w ⟨a, b, ha, hb, hab⟩ ↦ by
        refine (mk_eq_mk_iff' _ _ _ _).2
          ⟨algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) a, funext fun k ↦ ?_⟩
        have ha' : algebraMap R (FractionRing R) a ≠ 0 :=
          fun h0 ↦ ha (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
        have hk : algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (v.1 k) =
            algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) (w.1 k) := by
          rw [← map_mul, ← map_mul]
          exact congrArg (algebraMap R (FractionRing R)) (congrFun hab k)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff ha', mul_comm (algebraMap R (FractionRing R) (v.1 k)),
          hk])
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      induction p using Quotient.ind with | _ v =>
      induction q using Quotient.ind with | _ w =>
      obtain ⟨α, hα⟩ := (mk_eq_mk_iff' _ _ _ _).1 hpq
      obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) α
      have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
      have hα0 : α ≠ 0 := fun h0 ↦
        (algebraMap_comp_ne_zero v.2) (by rw [← hα, h0, zero_smul])
      have hb0 : b ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hs
        rcases mul_eq_zero.mp hs with h | h
        · exact hα0 h
        · exact hs0 (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
      refine (NonzeroScalarProjectivization.mk_eq_mk_iff v.2 w.2).2
        ⟨s, b, hs0, hb0, funext fun k ↦ ?_⟩
      apply IsFractionRing.injective R (FractionRing R)
      have hk := congrFun hα k
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hk ⊢
      calc algebraMap R (FractionRing R) (s : R) * algebraMap R (FractionRing R) (v.1 k)
          = algebraMap R (FractionRing R) (s : R) *
              (α * algebraMap R (FractionRing R) (w.1 k)) := by rw [hk]
        _ = (α * algebraMap R (FractionRing R) (s : R)) *
              algebraMap R (FractionRing R) (w.1 k) := by ring
        _ = algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) (w.1 k) := by rw [hs]
    · intro q
      induction q using SemifieldProjectivization.ind with | h u hu =>
      obtain ⟨d, v, hd, hdv⟩ := exists_clear_denominators u
      have hd' : algebraMap R (FractionRing R) d ≠ 0 :=
        fun h0 ↦ hd (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
      have hv : v ≠ 0 := fun hv0 ↦ hu <| funext fun k ↦ by
        have hk := hdv k; rw [hv0, Pi.zero_apply, map_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_left hd'
      refine ⟨NonzeroScalarProjectivization.mk v hv, ?_⟩
      exact (mk_eq_mk_iff' _ _ _ _).2 ⟨algebraMap R (FractionRing R) d, funext fun k ↦ hdv k⟩
  exact Equiv.ofBijective f hbij

/-- Evaluation of `nonzeroScalarProjectivizationEquivFractionRing` on a representative. -/
@[simp] theorem nonzeroScalarProjectivizationEquivFractionRing_mk {R : Type*} [CommRing R]
    [IsDomain R] {n : ℕ} (v : Fin n → R) (hv : v ≠ 0) :
    nonzeroScalarProjectivizationEquivFractionRing R n (NonzeroScalarProjectivization.mk v hv) =
      mk (FractionRing R) (fun k ↦ algebraMap R (FractionRing R) (v k))
        (algebraMap_comp_ne_zero hv) := by rfl

/-- `nonzeroScalarProjectivizationEquivFractionRing` preserves and reflects collinearity. -/
theorem nonzeroScalarProjectivizationEquivFractionRing_collinear_iff {R : Type*} [CommRing R]
    [IsDomain R] {n : ℕ} (p₁ p₂ p₃ : NonzeroScalarProjectivization R n) :
    NonzeroScalarCollinear p₁ p₂ p₃ ↔
      Collinear (nonzeroScalarProjectivizationEquivFractionRing R n p₁)
        (nonzeroScalarProjectivizationEquivFractionRing R n p₂)
        (nonzeroScalarProjectivizationEquivFractionRing R n p₃) := by
  induction p₁ using Quotient.ind with | _ v₁ =>
  induction p₂ using Quotient.ind with | _ v₂ =>
  induction p₃ using Quotient.ind with | _ v₃ =>
  change NonzeroScalarCollinear (NonzeroScalarProjectivization.mk v₁.1 v₁.2)
      (NonzeroScalarProjectivization.mk v₂.1 v₂.2)
      (NonzeroScalarProjectivization.mk v₃.1 v₃.2) ↔
    Collinear
      (nonzeroScalarProjectivizationEquivFractionRing R n
        (NonzeroScalarProjectivization.mk v₁.1 v₁.2))
      (nonzeroScalarProjectivizationEquivFractionRing R n
        (NonzeroScalarProjectivization.mk v₂.1 v₂.2))
      (nonzeroScalarProjectivizationEquivFractionRing R n
        (NonzeroScalarProjectivization.mk v₃.1 v₃.2))
  rw [nonzeroScalarProjectivizationEquivFractionRing_mk,
    nonzeroScalarProjectivizationEquivFractionRing_mk,
    nonzeroScalarProjectivizationEquivFractionRing_mk,
    nonzeroScalarCollinear_mk_iff, collinear_mk_iff]
  constructor
  · rintro ⟨c, a, b, hc, hcab⟩
    have hc' : algebraMap R (FractionRing R) c ≠ 0 :=
      fun h0 ↦ hc (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
    refine ⟨algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) c,
      algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) c, funext fun k ↦ ?_⟩
    have hk := congrArg (algebraMap R (FractionRing R)) (congrFun hcab k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at hk ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hc',
      mul_comm (algebraMap R (FractionRing R) (v₁.1 k)), hk]
  · rintro ⟨α, β, hαβ⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) α
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors R) β
    refine ⟨(s : R) * (t : R), a * (t : R), b * (s : R),
      mul_ne_zero (nonZeroDivisors.ne_zero s.2) (nonZeroDivisors.ne_zero t.2), funext fun k ↦ ?_⟩
    apply IsFractionRing.injective R (FractionRing R)
    have hk := congrFun hαβ k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at hk ⊢
    calc algebraMap R (FractionRing R) (s : R) * algebraMap R (FractionRing R) (t : R) *
          algebraMap R (FractionRing R) (v₁.1 k)
        = algebraMap R (FractionRing R) (s : R) * algebraMap R (FractionRing R) (t : R) *
            (α * algebraMap R (FractionRing R) (v₂.1 k) +
              β * algebraMap R (FractionRing R) (v₃.1 k)) := by rw [← hk]
      _ = (α * algebraMap R (FractionRing R) (s : R)) * algebraMap R (FractionRing R) (t : R) *
            algebraMap R (FractionRing R) (v₂.1 k) +
          (β * algebraMap R (FractionRing R) (t : R)) * algebraMap R (FractionRing R) (s : R) *
            algebraMap R (FractionRing R) (v₃.1 k) := by ring
      _ = algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (t : R) *
            algebraMap R (FractionRing R) (v₂.1 k) +
          algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) (s : R) *
            algebraMap R (FractionRing R) (v₃.1 k) := by rw [hs, ht]

/-- Over any discrete valuation ring `R` and rank `n ≥ 1`, there is a nonzero uniformizer `π : R`
such that `R • (π • e₀)` is a proper submodule of `R • e₀` (so the rank-1 submodule lattice and
the nonzero-scalar quotient disagree). -/
theorem exists_strictly_nested_rankOne_submodules_of_isDiscreteValuationRing (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∃ π : R, π ≠ 0 ∧
      Submodule.span R ({π • (Pi.single ⟨0, by omega⟩ (1 : R) : Fin n → R)} : Set (Fin n → R)) <
        Submodule.span R ({(Pi.single ⟨0, by omega⟩ (1 : R) : Fin n → R)} : Set (Fin n → R)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := R)
  let i0 : Fin n := ⟨0, by omega⟩
  let e0 : Fin n → R := Pi.single i0 1
  refine ⟨π, hπ.ne_zero, lt_of_le_of_ne ?_ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ π (Submodule.subset_span rfl)
  · intro heq
    have hmem : e0 ∈ Submodule.span R ({π • e0} : Set (Fin n → R)) :=
      heq.symm ▸ Submodule.subset_span rfl
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 : r * π = 1 := by simpa [e0, smul_smul] using congrFun hr i0
    exact hπ.not_isUnit ⟨⟨π, r, mul_comm r π ▸ h0, h0⟩, rfl⟩

scoped instance instIsPrimeSpanTwo : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2 Int.prime_two

/-- The concrete non-semifield linear semiring `ℤ_{(2)}`, the localization of `ℤ` at `(2)`. -/
abbrev TwoLocalizedInt : Type := Localization.AtPrime (Ideal.span {(2 : ℤ)})

scoped instance instIsDomainTwoLocalizedInt : IsDomain TwoLocalizedInt :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)

scoped instance instIsDiscreteValuationRingTwoLocalizedInt :
    IsDiscreteValuationRing TwoLocalizedInt :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (A := ℤ) (P := Ideal.span {(2 : ℤ)}) (by simp) TwoLocalizedInt

/-- **Erratum 1 concrete witness**: `TwoLocalizedInt = ℤ_{(2)}` and `FractionRing ℤ_{(2)}` are both
linear semirings, they are not semiring-isomorphic, their rank-3 nonzero-scalar projective spaces
are bijectively collinearity-preserving equivalent, and `ℤ_{(2)}³` has strictly nested rank-1
submodules. -/
theorem erratum1_twoLocalizedInt_witness :
    IsLinearSemiring TwoLocalizedInt ∧
    IsLinearSemiring (FractionRing TwoLocalizedInt) ∧
    IsEmpty (TwoLocalizedInt ≃+* FractionRing TwoLocalizedInt) ∧
    (∃ Φ : NonzeroScalarProjectivization TwoLocalizedInt 3 ≃
        SemifieldProjectivization (FractionRing TwoLocalizedInt)
          (Fin 3 → FractionRing TwoLocalizedInt),
      ∀ p₁ p₂ p₃, NonzeroScalarCollinear p₁ p₂ p₃ ↔ Collinear (Φ p₁) (Φ p₂) (Φ p₃)) ∧
    (∃ π : TwoLocalizedInt, π ≠ 0 ∧
      Submodule.span TwoLocalizedInt
          ({π • (Pi.single 0 (1 : TwoLocalizedInt) : Fin 3 → TwoLocalizedInt)} : Set _) <
        Submodule.span TwoLocalizedInt
          ({(Pi.single 0 (1 : TwoLocalizedInt) : Fin 3 → TwoLocalizedInt)} : Set _)) :=
  ⟨isLinearSemiring_of_isDiscreteValuationRing TwoLocalizedInt,
    isLinearSemiring_of_field (FractionRing TwoLocalizedInt),
    isEmpty_ringEquiv_fractionRing_of_isDiscreteValuationRing TwoLocalizedInt,
    ⟨nonzeroScalarProjectivizationEquivFractionRing TwoLocalizedInt 3,
      nonzeroScalarProjectivizationEquivFractionRing_collinear_iff⟩,
    exists_strictly_nested_rankOne_submodules_of_isDiscreteValuationRing TwoLocalizedInt
      (n := 3) (by decide)⟩

end Erratum1NonSemifieldLinearSemiring

/-! ### Section 3 Erratum 2: Kernel of `π'(V) → Aut(ℙ(V))` Is `Rˣ`, Not `Aut(R)` -/

section Erratum2KernelNotAutR

private noncomputable def withBotMulTwo : WithBot ℝ → WithBot ℝ
  | ⊥ => ⊥
  | (r : ℝ) => ((2 * r : ℝ) : WithBot ℝ)

private noncomputable def withBotDivTwo : WithBot ℝ → WithBot ℝ
  | ⊥ => ⊥
  | (r : ℝ) => ((r / 2 : ℝ) : WithBot ℝ)

/-- The nontrivial semiring automorphism `x ↦ 2 * x` (fixing `⊥`) on `MaxTropical (WithBot ℝ)`. -/
noncomputable def maxTropicalScaleTwo : MaxTropical (WithBot ℝ) ≃+* MaxTropical (WithBot ℝ) where
  toFun x := MaxTropical.trop (withBotMulTwo (MaxTropical.untrop x))
  invFun x := MaxTropical.trop (withBotDivTwo (MaxTropical.untrop x))
  left_inv x := by
    dsimp only
    rw [MaxTropical.untrop_trop]
    cases hx : MaxTropical.untrop x with
    | bot => simp only [withBotMulTwo, withBotDivTwo]; rw [← hx]; exact MaxTropical.trop_untrop x
    | coe r =>
      simp only [withBotMulTwo, withBotDivTwo]
      rw [show (2 * r) / 2 = r by ring, ← hx]; exact MaxTropical.trop_untrop x
  right_inv x := by
    dsimp only
    rw [MaxTropical.untrop_trop]
    cases hx : MaxTropical.untrop x with
    | bot => simp only [withBotMulTwo, withBotDivTwo]; rw [← hx]; exact MaxTropical.trop_untrop x
    | coe r =>
      simp only [withBotMulTwo, withBotDivTwo]
      rw [show 2 * (r / 2) = r by ring, ← hx]; exact MaxTropical.trop_untrop x
  map_mul' x y := by
    change MaxTropical.trop (withBotMulTwo (MaxTropical.untrop x + MaxTropical.untrop y)) =
      MaxTropical.trop (withBotMulTwo (MaxTropical.untrop x) +
        withBotMulTwo (MaxTropical.untrop y))
    cases hx : MaxTropical.untrop x with
    | bot => simp [withBotMulTwo]
    | coe a =>
      cases hy : MaxTropical.untrop y with
      | bot => simp [withBotMulTwo]
      | coe b =>
        simp only [← WithBot.coe_add, withBotMulTwo]
        congr 2; ring
  map_add' x y := by
    change MaxTropical.trop (withBotMulTwo (MaxTropical.untrop x ⊔ MaxTropical.untrop y)) =
      MaxTropical.trop (withBotMulTwo (MaxTropical.untrop x) ⊔
        withBotMulTwo (MaxTropical.untrop y))
    cases hx : MaxTropical.untrop x with
    | bot => simp [withBotMulTwo]
    | coe a =>
      cases hy : MaxTropical.untrop y with
      | bot => simp [withBotMulTwo]
      | coe b =>
        simp only [withBotMulTwo, ← WithBot.coe_sup]
        congr 2
        change 2 * max a b = max (2 * a) (2 * b)
        exact mul_max_of_nonneg a b (by norm_num : (0 : ℝ) ≤ 2)

/-- Evaluation of `maxTropicalScaleTwo` on finite reals. -/
@[simp] theorem maxTropicalScaleTwo_trop_coe (r : ℝ) :
    maxTropicalScaleTwo (MaxTropical.trop (r : WithBot ℝ)) =
      MaxTropical.trop ((2 * r : ℝ) : WithBot ℝ) := by rfl

/-- Evaluation of `maxTropicalScaleTwo` on `0 = trop ⊥`. -/
@[simp] theorem maxTropicalScaleTwo_zero :
    maxTropicalScaleTwo (0 : MaxTropical (WithBot ℝ)) = 0 := map_zero _

/-- The componentwise lift of `maxTropicalScaleTwo` to a semiring semi-linear automorphism in
`SemifieldSemilinearAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ))`. -/
noncomputable def maxTropicalScaleTwoAut :
    SemifieldSemilinearAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ)) :=
  ⟨maxTropicalScaleTwo,
    { toFun := fun v i ↦ maxTropicalScaleTwo (v i)
      invFun := fun v i ↦ maxTropicalScaleTwo.symm (v i)
      left_inv := fun v ↦ funext fun i ↦ maxTropicalScaleTwo.symm_apply_apply (v i)
      right_inv := fun v ↦ funext fun i ↦ maxTropicalScaleTwo.apply_symm_apply (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add maxTropicalScaleTwo (u i) (v i)
      map_smul' := fun c v ↦ funext fun i ↦ map_mul maxTropicalScaleTwo c (v i) }⟩

/-- Evaluation of `maxTropicalScaleTwoAut.linearEquiv`. -/
@[simp] theorem maxTropicalScaleTwoAut_linearEquiv_apply
    (v : Fin 3 → MaxTropical (WithBot ℝ)) (i : Fin 3) :
    maxTropicalScaleTwoAut.linearEquiv v i = maxTropicalScaleTwo (v i) := by rfl

/-- **Erratum 2 witness**: Over `T = MaxTropical (WithBot ℝ)`, the componentwise lift of the
semiring automorphism `x ↦ 2 * x` induces a non-identity collineation on `𝕋ℙ²` (and therefore does
not lie in `semifieldScalarSubgroup`). -/
theorem erratum2_maxTropicalScaleTwoAut_ne_one :
    toSemifieldCollineationAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ))
      maxTropicalScaleTwoAut ≠ 1 := by
  let v : Fin 3 → MaxTropical (WithBot ℝ) := ![1, MaxTropical.trop ((1 : ℝ) : WithBot ℝ), 0]
  have hv : v ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := MaxTropical (WithBot ℝ)) (by simpa [v] using congrFun h0 0)
  intro h1
  have hp := congrArg
    (fun g : SemifieldCollineationAut (MaxTropical (WithBot ℝ))
      (Fin 3 → MaxTropical (WithBot ℝ)) ↦ g.toEquiv (mk (MaxTropical (WithBot ℝ)) v hv)) h1
  rw [toSemifieldCollineationAut_toEquiv, semilinearMapEquiv_mk,
    SemifieldCollineationAut.toEquiv_one, Equiv.Perm.one_apply] at hp
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' _ _ _ _).1 hp
  have h0 : c * (1 : MaxTropical (WithBot ℝ)) = 1 := by
    have := congrFun hc 0
    rw [Pi.smul_apply, smul_eq_mul, maxTropicalScaleTwoAut_linearEquiv_apply] at this
    simpa [v] using this
  have h1' : c * MaxTropical.trop ((1 : ℝ) : WithBot ℝ) =
      MaxTropical.trop ((2 * 1 : ℝ) : WithBot ℝ) := by
    have := congrFun hc 1
    rw [Pi.smul_apply, smul_eq_mul, maxTropicalScaleTwoAut_linearEquiv_apply] at this
    change c * MaxTropical.trop ((1 : ℝ) : WithBot ℝ) =
      maxTropicalScaleTwo (MaxTropical.trop ((1 : ℝ) : WithBot ℝ)) at this
    rwa [maxTropicalScaleTwo_trop_coe] at this
  rw [mul_one] at h0; rw [h0, one_mul] at h1'
  have hbot := congrArg MaxTropical.untrop h1'
  simp at hbot

end Erratum2KernelNotAutR

/-! ### Section 3 Erratum 3: `Aut(𝕋ℙ²)` Strictly Contains Non-Permutation Automorphisms -/

section Erratum3AutTP2LargerThanS3

/-- For any unit `u : (MaxTropical (WithBot ℝ))ˣ`, the diagonal linear automorphism scaling the
0-th coordinate by `u` and fixing coordinates `1` and `2`. -/
noncomputable def diagFirstAut (u : (MaxTropical (WithBot ℝ))ˣ) :
    SemifieldSemilinearAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ)) :=
  let T := MaxTropical (WithBot ℝ)
  ⟨RingEquiv.refl T,
    { toFun := fun v i ↦ if i = 0 then (u : T) * v i else v i
      invFun := fun v i ↦ if i = 0 then (u⁻¹ : T) * v i else v i
      left_inv := fun v ↦ funext fun i ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi]
      right_inv := fun v ↦ funext fun i ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi]
      map_add' := fun v w ↦ funext fun i ↦ by
        by_cases hi : i = 0
        · simp [hi, mul_add]
        · simp [hi]
      map_smul' := fun c v ↦ funext fun i ↦ by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingEquiv.toRingHom_eq_coe]
          exact mul_left_comm (u : T) c (v 0)
        · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingEquiv.toRingHom_eq_coe]
          rfl }⟩

/-- Evaluation of `diagFirstAut u`. -/
@[simp] theorem diagFirstAut_linearEquiv_apply (u : (MaxTropical (WithBot ℝ))ˣ)
    (v : Fin 3 → MaxTropical (WithBot ℝ)) (i : Fin 3) :
    (diagFirstAut u).linearEquiv v i =
      if i = 0 then (u : MaxTropical (WithBot ℝ)) * v i else v i := by rfl

/-- The group homomorphism `(MaxTropical (WithBot ℝ))ˣ →* SemifieldCollineationAut` given by
scaling coordinate `0`. -/
noncomputable def diagFirstCollineation :
    (MaxTropical (WithBot ℝ))ˣ →*
      SemifieldCollineationAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ)) where
  toFun u := toSemifieldCollineationAut _ _ (diagFirstAut u)
  map_one' := by
    apply SemifieldCollineationAut.ext; ext p
    induction p using SemifieldProjectivization.ind with | h v hv =>
    simp only [toSemifieldCollineationAut_toEquiv, semilinearMapEquiv_mk,
      SemifieldCollineationAut.toEquiv_one, Equiv.Perm.one_apply]
    congr 1; ext i; rw [diagFirstAut_linearEquiv_apply]; by_cases hi : i = 0 <;> simp [hi]
  map_mul' u w := by
    apply SemifieldCollineationAut.ext; ext p
    induction p using SemifieldProjectivization.ind with | h v hv =>
    simp only [toSemifieldCollineationAut_toEquiv, SemifieldCollineationAut.toEquiv_mul,
      Equiv.Perm.mul_apply, semilinearMapEquiv_mk]
    congr 1; ext i
    rw [diagFirstAut_linearEquiv_apply, diagFirstAut_linearEquiv_apply,
      diagFirstAut_linearEquiv_apply]
    by_cases hi : i = 0 <;> simp [hi, mul_assoc]

/-- Evaluation of `diagFirstCollineation`. -/
@[simp] theorem diagFirstCollineation_apply (u : (MaxTropical (WithBot ℝ))ˣ) :
    diagFirstCollineation u =
      toSemifieldCollineationAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ))
        (diagFirstAut u) := by rfl

/-- Every diagonal collineation `diagFirstCollineation u` fixes all three coordinate basis points
`e₀^trop, e₁^trop, e₂^trop` of `𝕋ℙ²`. -/
theorem diagFirstCollineation_fixes_basis (u : (MaxTropical (WithBot ℝ))ˣ) (k : Fin 3) :
    (diagFirstCollineation u).toEquiv
      (mk (MaxTropical (WithBot ℝ)) (Pi.single k 1) (piSingle_ne_zero k)) =
      mk (MaxTropical (WithBot ℝ)) (Pi.single k 1) (piSingle_ne_zero k) := by
  let T := MaxTropical (WithBot ℝ)
  rw [diagFirstCollineation_apply, toSemifieldCollineationAut_toEquiv, semilinearMapEquiv_mk]
  by_cases hk : k = 0
  · subst hk
    refine (mk_eq_mk_iff' _ _ _ _).2 ⟨(u : T), funext fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, diagFirstAut_linearEquiv_apply]
    by_cases hi : i = 0 <;> simp [hi]
  · congr 1; ext i; rw [diagFirstAut_linearEquiv_apply]
    by_cases hi : i = 0
    · subst hi; simp [Ne.symm hk]
    · simp [hi]

/-- `diagFirstCollineation` is injective, embedding `(MaxTropical (WithBot ℝ))ˣ ≃ (ℝ, +)` into the
pointwise stabilizer of the three coordinate vertices of `𝕋ℙ²`. -/
theorem diagFirstCollineation_injective : Function.Injective diagFirstCollineation := by
  let T := MaxTropical (WithBot ℝ)
  intro u w huw
  let v : Fin 3 → T := fun _ ↦ 1
  have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hp := congrArg (fun g : SemifieldCollineationAut T (Fin 3 → T) ↦ g.toEquiv (mk T v hv)) huw
  rw [diagFirstCollineation_apply, diagFirstCollineation_apply, toSemifieldCollineationAut_toEquiv,
    toSemifieldCollineationAut_toEquiv, semilinearMapEquiv_mk, semilinearMapEquiv_mk] at hp
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' _ _ _ _).1 hp
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  rw [Pi.smul_apply, smul_eq_mul, diagFirstAut_linearEquiv_apply,
    diagFirstAut_linearEquiv_apply] at h0 h1
  simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_one] at h0 h1
  rw [h1, one_mul] at h0
  exact Units.ext h0.symm

/-- **Erratum 3 witness**: There exists a collineation `g ∈ Aut(𝕋ℙ²)` that fixes all three
coordinate basis points `e₀^trop, e₁^trop, e₂^trop` yet satisfies `g ≠ 1` (so `Aut(𝕋ℙ²)` is
strictly larger than the coordinate permutation group `S₃`). -/
theorem erratum3_fixes_basis_ne_one :
    ∃ g : SemifieldCollineationAut (MaxTropical (WithBot ℝ)) (Fin 3 → MaxTropical (WithBot ℝ)),
      (∀ k : Fin 3,
        g.toEquiv (mk (MaxTropical (WithBot ℝ)) (Pi.single k 1) (piSingle_ne_zero k)) =
          mk (MaxTropical (WithBot ℝ)) (Pi.single k 1) (piSingle_ne_zero k)) ∧
      g ≠ 1 := by
  let T := MaxTropical (WithBot ℝ)
  have hne : MaxTropical.trop ((1 : ℝ) : WithBot ℝ) ≠ (0 : T) := by
    intro h0
    have := congrArg MaxTropical.untrop h0
    simp at this
  let u : Tˣ := Units.mk0 (MaxTropical.trop ((1 : ℝ) : WithBot ℝ)) hne
  refine ⟨diagFirstCollineation u, diagFirstCollineation_fixes_basis u, fun h1 ↦ ?_⟩
  have hu1 : u = 1 :=
    diagFirstCollineation_injective (h1.trans (map_one diagFirstCollineation).symm)
  have hval := congrArg (fun x : Tˣ ↦ MaxTropical.untrop (x : T)) hu1
  simp [u] at hval

end Erratum3AutTP2LargerThanS3

end Papers.arxiv_2108_01918
