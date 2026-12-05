module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differential Function Fields and Extensions

This module sets up the differential field `K = k(t, x₁, …, xₙ)` (`ParamRatFunc k n`), its
commuting partial derivations `∂_t` (`derivT`) and `∂_{x_i}` (`derivX i`), quotient/inverse
derivation rules (`derivation_div`, `derivation_inv`), the subfields `k(t)` and `k(x₁, …, xₙ)`
characterized as constant fields in characteristic zero, and abstract differential field extensions
`DiffExtension k n U` with constant subfields `C_t`, `C_x`, `C = C_t ∩ C_x`, split/semisplit
elements, and linear disjointness of `C_t` and `C_x` over `C`.

Corresponds to Section 2 and Notation (lines 229–234, 492–494, 544–550) of
`main.tex` (`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open MvPolynomial

section GeneralDerivation

/-- Quotient rule for a derivation on a field. -/
theorem derivation_div {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a b : F) :
    D (a / b) = (b * D a - a * D b) / b ^ 2 := by
  by_cases hb : b = 0
  · simp [hb]
  · have h := D.leibniz (a / b) b
    rw [div_mul_cancel₀ _ hb] at h
    have h' : b * D (a / b) = D a - (a / b) * D b := by
      rw [h]; simp only [smul_eq_mul]; ring
    rw [eq_div_iff (pow_ne_zero 2 hb)]
    have h'' : b * (b * D (a / b)) = b * (D a - a / b * D b) := congrArg (b * ·) h'
    have hmul : b * (a / b * D b) = a * D b := by
      rw [← mul_assoc, mul_div_cancel₀ _ hb]
    calc
      D (a / b) * b ^ 2 = b * (b * D (a / b)) := by ring
      _ = b * D a - b * (a / b * D b) := by rw [h'', mul_sub]
      _ = b * D a - a * D b := by rw [hmul]

/-- Power-minus-one rule for a derivation on a field. -/
theorem derivation_inv {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a : F) :
    D a⁻¹ = -D a / a ^ 2 := by
  simpa using derivation_div D 1 a

/-- Two derivations on a field that commute on a domain commute on its fraction field. -/
theorem derivation_comm_of_isFractionRing {R A F : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Field F] [Algebra R F] [Algebra A F]
    [IsFractionRing A F] (D₁ D₂ : Derivation R F F)
    (hcomm : ∀ a : A, D₁ (D₂ (algebraMap A F a)) = D₂ (D₁ (algebraMap A F a)))
    (x : F) : D₁ (D₂ x) = D₂ (D₁ x) := by
  obtain ⟨a, s, hs_mem, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hs : algebraMap A F s ≠ 0 := by
    intro h0
    have hs0 : s = 0 := FaithfulSMul.algebraMap_injective A F (by simpa using h0)
    exact mem_nonZeroDivisors_iff_ne_zero.mp hs_mem hs0
  have hca := hcomm a
  have hcs := hcomm s
  simp only [derivation_div, map_sub, Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow]
  field_simp [hs]
  rw [hca, hcs]
  ring

end GeneralDerivation

section ParamRatFunc

variable (k : Type*) [Field k] (n : ℕ)

/-- The polynomial ring `k[t, x₁, …, xₙ]` where `none` represents `t` and `some i` is `x_i`. -/
abbrev ParamPoly := MvPolynomial (Option (Fin n)) k

/-- The rational function field `K = k(t, x₁, …, xₙ)`. -/
abbrev ParamRatFunc := FractionRing (MvPolynomial (Option (Fin n)) k)

/-- The coordinate polynomial `t` in `k[t, x₁, …, xₙ]`. -/
def polyT : ParamPoly k n := MvPolynomial.X none

theorem polyT_eq : polyT k n = MvPolynomial.X none := by rfl

/-- The coordinate polynomial `x_i` in `k[t, x₁, …, xₙ]`. -/
def polyX (i : Fin n) : ParamPoly k n := MvPolynomial.X (some i)

theorem polyX_eq (i : Fin n) : polyX k n i = MvPolynomial.X (some i) := by rfl

/-- The element `t` in `K = k(t, x₁, …, xₙ)`. -/
def varT : ParamRatFunc k n := algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyT k n)

theorem varT_eq : varT k n = algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyT k n) := by rfl

/-- The element `x_i` in `K = k(t, x₁, …, xₙ)`. -/
def varX (i : Fin n) : ParamRatFunc k n :=
  algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyX k n i)

theorem varX_eq (i : Fin n) :
    varX k n i = algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyX k n i) := by rfl

/-- Partial derivation on `K = k(t, x₁, …, xₙ)` with respect to variable `v : Option (Fin n)`. -/
def paramDeriv (v : Option (Fin n)) :
    Derivation k (ParamRatFunc k n) (ParamRatFunc k n) :=
  ((Algebra.linearMap (ParamPoly k n) (ParamRatFunc k n)).compDer
    (MvPolynomial.pderiv v)).extendOfIsLocalization (nonZeroDivisors (ParamPoly k n))

/-- The derivation `∂_t` on `K = k(t, x₁, …, xₙ)`. -/
def derivT : Derivation k (ParamRatFunc k n) (ParamRatFunc k n) :=
  paramDeriv k n none

/-- The derivation `∂_{x_i}` on `K = k(t, x₁, …, xₙ)`. -/
def derivX (i : Fin n) : Derivation k (ParamRatFunc k n) (ParamRatFunc k n) :=
  paramDeriv k n (some i)

/-- Action of `paramDeriv` on polynomials. -/
@[simp]
theorem paramDeriv_algebraMap (v : Option (Fin n)) (p : ParamPoly k n) :
    paramDeriv k n v (algebraMap (ParamPoly k n) (ParamRatFunc k n) p) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.pderiv v p) := by
  simp [paramDeriv]

/-- Action of `derivT` on polynomials. -/
theorem derivT_eq : derivT k n = paramDeriv k n none := by rfl

theorem derivX_eq (i : Fin n) : derivX k n i = paramDeriv k n (some i) := by rfl

@[simp]
theorem derivT_algebraMap (p : ParamPoly k n) :
    derivT k n (algebraMap (ParamPoly k n) (ParamRatFunc k n) p) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.pderiv none p) :=
  paramDeriv_algebraMap k n none p

/-- Action of `derivX i` on polynomials. -/
@[simp]
theorem derivX_algebraMap (i : Fin n) (p : ParamPoly k n) :
    derivX k n i (algebraMap (ParamPoly k n) (ParamRatFunc k n) p) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.pderiv (some i) p) :=
  paramDeriv_algebraMap k n (some i) p

@[simp]
theorem derivT_varT : derivT k n (varT k n) = 1 := by
  simp [varT, polyT]

@[simp]
theorem derivT_varX (i : Fin n) : derivT k n (varX k n i) = 0 := by
  simp [varX, polyX]

@[simp]
theorem derivX_varT (i : Fin n) : derivX k n i (varT k n) = 0 := by
  simp [varT, polyT]

@[simp]
theorem derivX_varX_self (i : Fin n) : derivX k n i (varX k n i) = 1 := by
  simp [varX, polyX]

@[simp]
theorem derivX_varX_of_ne {i j : Fin n} (h : j ≠ i) : derivX k n i (varX k n j) = 0 := by
  simp [varX, polyX, MvPolynomial.pderiv_X_of_ne (fun h' ↦ h (Option.some.inj h'))]

/-- The partial derivations on `K = k(t, x₁, …, xₙ)` commute pairwise. -/
theorem paramDeriv_comm (u v : Option (Fin n)) (a : ParamRatFunc k n) :
    paramDeriv k n u (paramDeriv k n v a) = paramDeriv k n v (paramDeriv k n u a) := by
  apply derivation_comm_of_isFractionRing (A := ParamPoly k n)
  intro p
  simp only [paramDeriv_algebraMap, MvPolynomial.pderiv_comm]

/-- The univariate derivation `d/dt` on `k(t) = RatFunc k`. -/
def ratFuncDerivT : Derivation k (RatFunc k) (RatFunc k) :=
  ((Algebra.linearMap (Polynomial k) (RatFunc k)).compDer
    (Polynomial.derivative' (R := k))).extendOfIsLocalization (nonZeroDivisors (Polynomial k))

/-- Action of `ratFuncDerivT` on polynomials in `k[t]`. -/
@[simp]
theorem ratFuncDerivT_algebraMap (p : Polynomial k) :
    ratFuncDerivT k (algebraMap (Polynomial k) (RatFunc k) p) =
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.derivative p) := by
  simp [ratFuncDerivT]

/-- Inclusion of `k[t]` into `k[t, x₁, …, xₙ]` sending `X ↦ t`. -/
def polyTToParam : Polynomial k →ₐ[k] ParamPoly k n :=
  Polynomial.aeval (polyT k n)

@[simp]
theorem polyTToParam_X : polyTToParam k n Polynomial.X = polyT k n := by
  simp [polyTToParam]

@[simp]
theorem polyTToParam_C (a : k) : polyTToParam k n (Polynomial.C a) = MvPolynomial.C a := by
  simp [polyTToParam, MvPolynomial.algebraMap_eq]

@[simp]
theorem polyTToParam_monomial (m : ℕ) (a : k) :
    polyTToParam k n (Polynomial.monomial m a) = MvPolynomial.C a * polyT k n ^ m := by
  simp [polyTToParam, MvPolynomial.algebraMap_eq]

theorem polyTToParam_injective : Function.Injective (polyTToParam k n) := by
  intro p q h
  have h1 : ∀ m : ℕ, p.coeff m = q.coeff m := by
    intro m
    have hc := congrArg (fun f : ParamPoly k n ↦ f.coeff (Finsupp.single none m)) h
    have hcoeff : ∀ r : Polynomial k,
        (polyTToParam k n r).coeff (Finsupp.single none m) = r.coeff m := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial d c =>
        simp only [polyTToParam, polyT, Polynomial.aeval_monomial,
          MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
          Polynomial.coeff_monomial]
        by_cases hdm : d = m
        · subst hdm; simp
        · have hne : Finsupp.single (none : Option (Fin n)) d ≠ Finsupp.single none m := by
            intro heq
            have := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f none) heq
            simp only [Finsupp.single_eq_same] at this
            exact hdm this
          simp [hdm, hne]
    rwa [hcoeff p, hcoeff q] at hc
  ext m
  exact h1 m

private lemma polyTToParam_comp_injective :
    Function.Injective
      ((IsScalarTower.toAlgHom k (ParamPoly k n) (ParamRatFunc k n)).comp (polyTToParam k n)) :=
  (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)).comp
    (polyTToParam_injective k n)

/-- Inclusion of `k(t)` into `K = k(t, x₁, …, xₙ)`. -/
def ratFuncToParam : RatFunc k →ₐ[k] ParamRatFunc k n :=
  IsFractionRing.liftAlgHom (K := RatFunc k) (polyTToParam_comp_injective k n)

theorem ratFuncToParam_injective : Function.Injective (ratFuncToParam k n) :=
  RingHom.injective (ratFuncToParam k n).toRingHom

@[simp]
theorem ratFuncToParam_algebraMap (p : Polynomial k) :
    ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) p) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyTToParam k n p) :=
  IsFractionRing.lift_algebraMap (polyTToParam_comp_injective k n) p

theorem ratFuncToParam_algebraMap_X :
    ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) = varT k n := by
  rw [ratFuncToParam_algebraMap, polyTToParam_X]
  rfl

/-- `polyTToParam` intertwines `Polynomial.derivative` with `MvPolynomial.pderiv none`. -/
theorem pderiv_none_polyTToParam (p : Polynomial k) :
    MvPolynomial.pderiv none (polyTToParam k n p) =
      polyTToParam k n (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    simp only [polyTToParam, polyT, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_natCast]
      ring

/-- `pderiv (some i)` annihilates `polyTToParam`. -/
theorem pderiv_some_polyTToParam (i : Fin n) (p : Polynomial k) :
    MvPolynomial.pderiv (some i) (polyTToParam k n p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    simp [polyTToParam, polyT]

/-- `ratFuncToParam` intertwines `ratFuncDerivT` with `derivT`. -/
theorem derivT_ratFuncToParam (f : RatFunc k) :
    derivT k n (ratFuncToParam k n f) = ratFuncToParam k n (ratFuncDerivT k f) := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) f
  simp only [map_div₀, derivation_div, ratFuncToParam_algebraMap, derivT_algebraMap,
    ratFuncDerivT_algebraMap, pderiv_none_polyTToParam, map_sub, map_mul, map_pow]

/-- `derivX i` vanishes on the image of `k(t)` in `K`. -/
theorem derivX_ratFuncToParam (i : Fin n) (f : RatFunc k) :
    derivX k n i (ratFuncToParam k n f) = 0 := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) f
  simp only [map_div₀, derivation_div, ratFuncToParam_algebraMap, derivX_algebraMap,
    pderiv_some_polyTToParam, map_zero, mul_zero, sub_self, zero_div]

/-- Inclusion of `k[x₁, …, xₙ]` into `k[t, x₁, …, xₙ]`. -/
def polyXToParam : MvPolynomial (Fin n) k →ₐ[k] ParamPoly k n :=
  MvPolynomial.rename some

theorem polyXToParam_injective : Function.Injective (polyXToParam k n) :=
  MvPolynomial.rename_injective some (Option.some_injective _)

private lemma polyXToParam_comp_injective :
    Function.Injective
      ((IsScalarTower.toAlgHom k (ParamPoly k n) (ParamRatFunc k n)).comp (polyXToParam k n)) :=
  (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)).comp
    (polyXToParam_injective k n)

/-- Inclusion of `k(x₁, …, xₙ)` into `K = k(t, x₁, …, xₙ)`. -/
def xRatFuncToParam : FractionRing (MvPolynomial (Fin n) k) →ₐ[k] ParamRatFunc k n :=
  IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin n) k))
    (polyXToParam_comp_injective k n)

theorem xRatFuncToParam_injective : Function.Injective (xRatFuncToParam k n) :=
  RingHom.injective (xRatFuncToParam k n).toRingHom

@[simp]
theorem xRatFuncToParam_algebraMap (p : MvPolynomial (Fin n) k) :
    xRatFuncToParam k n (algebraMap (MvPolynomial (Fin n) k) _ p) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyXToParam k n p) :=
  IsFractionRing.lift_algebraMap (polyXToParam_comp_injective k n) p

/-- `derivT` vanishes on `k(x₁, …, xₙ)`. -/
theorem derivT_xRatFuncToParam (f : FractionRing (MvPolynomial (Fin n) k)) :
    derivT k n (xRatFuncToParam k n f) = 0 := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) k) f
  have hkill : ∀ g : MvPolynomial (Fin n) k,
      MvPolynomial.pderiv none (polyXToParam k n g) = 0 := fun g ↦ by
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    intro hmem
    obtain ⟨i, _, hi⟩ := MvPolynomial.mem_vars_rename some g hmem
    exact Option.some_ne_none i hi
  simp only [map_div₀, derivation_div, xRatFuncToParam_algebraMap, derivT_algebraMap,
    hkill, map_zero, mul_zero, sub_self, zero_div]

section ConstantFields

variable [CharZero k]

private lemma pderiv_eq_zero_iff_notMem_vars {σ : Type*} (v : σ) (p : MvPolynomial σ k) :
    MvPolynomial.pderiv v p = 0 ↔ v ∉ p.vars := by
  classical
  constructor
  · intro hp hv
    rw [MvPolynomial.mem_vars_iff_mem_support] at hv
    obtain ⟨m, hm, hmv⟩ := hv
    have hmpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
    let m' : σ →₀ ℕ := m - Finsupp.single v 1
    have hm_eq : m' + Finsupp.single v 1 = m := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [m']; omega
      · simp [m', hw]
    have hcoeff := congrArg (fun f : MvPolynomial σ k ↦ f.coeff m') hp
    rw [MvPolynomial.coeff_pderiv, hm_eq] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hne1 : p.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hne2 : ((m' v : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' v)
    exact mul_ne_zero hne1 hne2 hcoeff
  · exact MvPolynomial.pderiv_eq_zero_of_notMem_vars

omit [CharZero k] in
private lemma degreeOf_pderiv_lt {σ : Type*} (v : σ) {p : MvPolynomial σ k}
    (hp : MvPolynomial.pderiv v p ≠ 0) :
    (MvPolynomial.pderiv v p).degreeOf v < p.degreeOf v := by
  classical
  have hpos : 0 < p.degreeOf v := by
    by_contra h0
    have h0' : p.degreeOf v = 0 := Nat.eq_zero_of_not_pos h0
    have hnot : v ∉ p.vars := by
      intro hv
      rw [MvPolynomial.mem_vars_iff_mem_support] at hv
      obtain ⟨m, hm, hmv⟩ := hv
      have hle : m v ≤ p.degreeOf v := MvPolynomial.monomial_le_degreeOf v hm
      have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hmv
      omega
    exact hp (MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot)
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos]
  intro m hm
  have hc : (MvPolynomial.pderiv v p).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have hm1 : p.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hc
  have hle : (m + Finsupp.single v 1 : σ →₀ ℕ) v ≤ p.degreeOf v :=
    MvPolynomial.monomial_le_degreeOf v (Finsupp.mem_support_iff.mpr hm1)
  have hval : (m + Finsupp.single v 1 : σ →₀ ℕ) v = m v + 1 := by simp
  omega

omit [CharZero k] in
private lemma pderiv_eq_zero_of_dvd_pderiv {σ : Type*} (v : σ)
    {q : MvPolynomial σ k} (hdvd : q ∣ MvPolynomial.pderiv v q) :
    MvPolynomial.pderiv v q = 0 := by
  by_contra hne
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hne hr
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; exact hne (map_zero _)
  have hdeg : (q * r).degreeOf v = q.degreeOf v + r.degreeOf v :=
    MvPolynomial.degreeOf_mul_eq hq0 hr0
  have hlt := degreeOf_pderiv_lt (k := k) v hne
  rw [hr, hdeg] at hlt
  omega

/-- If a rational function in `K` is annihilated by `paramDeriv k n v` for all `v` outside a set
`S`, then it can be written as `p / q` with `p, q` involving only variables in `S`. -/
theorem exists_fraction_vars_subset (S : Set (Option (Fin n))) (a : ParamRatFunc k n)
    (ha : ∀ v, v ∉ S → paramDeriv k n v a = 0) :
    ∃ p q : ParamPoly k n, q ≠ 0 ∧ (∀ v ∈ p.vars, v ∈ S) ∧ (∀ v ∈ q.vars, v ∈ S) ∧
      a = algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
        algebraMap (ParamPoly k n) (ParamRatFunc k n) q := by
  classical
  obtain ⟨p, q, hrel, hmk⟩ := IsFractionRing.exists_reduced_fraction (A := ParamPoly k n) a
  have hq0 : (q : ParamPoly k n) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.prop
  have ha_eq : a = algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
      algebraMap (ParamPoly k n) (ParamRatFunc k n) q := by
    rw [← hmk, IsFractionRing.mk'_eq_div]
  have hkill : ∀ v, v ∉ S → MvPolynomial.pderiv v p = 0 ∧
      MvPolynomial.pderiv v (q : ParamPoly k n) = 0 := by
    intro v hv
    have h0 := ha v hv
    rw [ha_eq, derivation_div, paramDeriv_algebraMap, paramDeriv_algebraMap] at h0
    have hq_alg : algebraMap (ParamPoly k n) (ParamRatFunc k n) (q : ParamPoly k n) ≠ 0 := by
      intro h
      exact hq0
        (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simp [h]))
    have hnum : algebraMap (ParamPoly k n) (ParamRatFunc k n) (q : ParamPoly k n) *
        algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.pderiv v p) -
        algebraMap (ParamPoly k n) (ParamRatFunc k n) p *
        algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.pderiv v q) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hq_alg)
    have hpoly : (q : ParamPoly k n) * MvPolynomial.pderiv v p =
        p * MvPolynomial.pderiv v (q : ParamPoly k n) := by
      apply FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
      simp only [map_mul]
      exact sub_eq_zero.mp hnum
    have hdvd : (q : ParamPoly k n) ∣ p * MvPolynomial.pderiv v (q : ParamPoly k n) :=
      ⟨MvPolynomial.pderiv v p, hpoly.symm⟩
    have hdvd_q : (q : ParamPoly k n) ∣ MvPolynomial.pderiv v (q : ParamPoly k n) :=
      hrel.symm.dvd_of_dvd_mul_left hdvd
    have hdq : MvPolynomial.pderiv v (q : ParamPoly k n) = 0 :=
      pderiv_eq_zero_of_dvd_pderiv k v hdvd_q
    rw [hdq, mul_zero] at hpoly
    have hdp : MvPolynomial.pderiv v p = 0 := (mul_eq_zero.mp hpoly).resolve_left hq0
    exact ⟨hdp, hdq⟩
  refine ⟨p, q, hq0, ?_, ?_, ha_eq⟩
  · intro v hv
    by_contra hns
    exact ((pderiv_eq_zero_iff_notMem_vars k v p).mp (hkill v hns).1) hv
  · intro v hv
    by_contra hns
    exact ((pderiv_eq_zero_iff_notMem_vars k v q).mp (hkill v hns).2) hv

omit [CharZero k] in
private lemma exists_polyTToParam_eq {p : ParamPoly k n}
    (hp : ∀ v ∈ p.vars, v = none) :
    ∃ q : Polynomial k, polyTToParam k n q = p := by
  classical
  refine ⟨MvPolynomial.eval₂ Polynomial.C
    (fun v ↦ match v with | none => Polynomial.X | some _ => 0) p, ?_⟩
  rw [MvPolynomial.eval₂_eq']
  simp only [map_sum, map_mul, polyTToParam, Polynomial.aeval_C]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_none : ∀ i : Fin n, m (some i) = 0 := by
    intro i
    by_contra hi
    have hmem : (some i : Option (Fin n)) ∈ p.vars :=
      (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩
    exact Option.some_ne_none i (hp _ hmem)
  have hprod : (∏ i : Option (Fin n),
      (match i with | none => Polynomial.X | some _ => (0 : Polynomial k)) ^ m i) =
      Polynomial.X ^ m none := by
    rw [Fintype.prod_option]
    have h1 : (∏ i : Fin n, (0 : Polynomial k) ^ m (some i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [hm_none i, pow_zero]
    rw [h1, mul_one]
  rw [hprod, map_pow, Polynomial.aeval_X, polyT, MvPolynomial.algebraMap_eq,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hsingle : Finsupp.single (none : Option (Fin n)) (m none) = m := by
    refine Finsupp.ext fun v ↦ ?_
    cases v with
    | none => simp
    | some i => simp [hm_none i]
  rw [hsingle]

omit [CharZero k] in
private lemma exists_polyXToParam_eq {p : ParamPoly k n}
    (hp : none ∉ p.vars) :
    ∃ q : MvPolynomial (Fin n) k, polyXToParam k n q = p := by
  classical
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C
    (fun v ↦ match v with | none => 0 | some i => MvPolynomial.X i) p, ?_⟩
  rw [MvPolynomial.eval₂_eq']
  simp only [map_sum, map_mul, polyXToParam, MvPolynomial.rename_C]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_none : m none = 0 := by
    by_contra h0
    exact hp ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h0⟩)
  rw [MvPolynomial.monomial_eq, map_prod, Fintype.prod_option, hm_none, pow_zero, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fintype.prod_option, hm_none, pow_zero, one_mul]
  simp

/-- An element of `K = k(t, x₁, …, xₙ)` lies in `k(t)` iff it is annihilated by all `∂_{x_i}`. -/
theorem mem_range_ratFuncToParam_iff_derivX_eq_zero (a : ParamRatFunc k n) :
    a ∈ Set.range (ratFuncToParam k n) ↔ ∀ i : Fin n, derivX k n i a = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ i
    exact derivX_ratFuncToParam k n i f
  · intro ha
    obtain ⟨p, q, hq0, hpv, hqv, ha_eq⟩ :=
      exists_fraction_vars_subset k n {none} a (fun v hv ↦ by
        cases v with
        | none => exact absurd rfl hv
        | some i => exact ha i)
    obtain ⟨p', rfl⟩ := exists_polyTToParam_eq k n (fun v hv ↦ Set.mem_singleton_iff.mp (hpv v hv))
    obtain ⟨q', rfl⟩ := exists_polyTToParam_eq k n (fun v hv ↦ Set.mem_singleton_iff.mp (hqv v hv))
    refine ⟨algebraMap (Polynomial k) (RatFunc k) p' /
      algebraMap (Polynomial k) (RatFunc k) q', ?_⟩
    simp [ha_eq]

/-- An element of `K = k(t, x₁, …, xₙ)` lies in `k(x₁, …, xₙ)` iff `∂_t a = 0`. -/
theorem mem_range_xRatFuncToParam_iff_derivT_eq_zero (a : ParamRatFunc k n) :
    a ∈ Set.range (xRatFuncToParam k n) ↔ derivT k n a = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact derivT_xRatFuncToParam k n f
  · intro ha
    obtain ⟨p, q, hq0, hpv, hqv, ha_eq⟩ :=
      exists_fraction_vars_subset k n {v | v ≠ none} a (fun v hv ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at hv
        subst hv
        exact ha)
    obtain ⟨p', rfl⟩ := exists_polyXToParam_eq k n (fun h ↦ hpv none h rfl)
    obtain ⟨q', rfl⟩ := exists_polyXToParam_eq k n (fun h ↦ hqv none h rfl)
    refine ⟨algebraMap (MvPolynomial (Fin n) k) _ p' /
      algebraMap (MvPolynomial (Fin n) k) _ q', ?_⟩
    simp [ha_eq]

end ConstantFields

end ParamRatFunc

section DiffExtension

/-- A differential field extension `U` of `K = k(t, x₁, …, xₙ)` equipped with commuting
`k`-derivations `∂_t` (`deriv none`) and `∂_{x_i}` (`deriv (some i)`) extending those on `K`. -/
class DiffExtension (k : Type*) [Field k] (n : ℕ) (U : Type*) [Field U]
    [Algebra k U] [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U] where
  /-- Partial derivation on `U` indexed by `none` (`∂_t`) and `some i` (`∂_{x_i}`). -/
  deriv : Option (Fin n) → Derivation k U U
  /-- Partial derivations on `U` commute pairwise. -/
  deriv_comm : ∀ u v a, deriv u (deriv v a) = deriv v (deriv u a)
  /-- Partial derivations on `U` extend the partial derivations on `K`. -/
  deriv_algebraMap : ∀ v a,
    deriv v (algebraMap (ParamRatFunc k n) U a) =
      algebraMap (ParamRatFunc k n) U (paramDeriv k n v a)

/-- `K = k(t, x₁, …, xₙ)` is canonically a differential extension of itself. -/
instance instDiffExtensionSelf (k : Type*) [Field k] (n : ℕ) :
    DiffExtension k n (ParamRatFunc k n) where
  deriv := paramDeriv k n
  deriv_comm := paramDeriv_comm k n
  deriv_algebraMap _ _ := rfl

variable (k : Type*) [Field k] (n : ℕ) (U : Type*) [Field U]
  [Algebra k U] [Algebra (ParamRatFunc k n) U] [IsScalarTower k (ParamRatFunc k n) U]
  [DiffExtension k n U]

/-- The derivation `∂_t` on `U`. -/
def extDerivT : Derivation k U U := DiffExtension.deriv (k := k) (n := n) (U := U) none

/-- The derivation `∂_{x_i}` on `U`. -/
def extDerivX (i : Fin n) : Derivation k U U :=
  DiffExtension.deriv (k := k) (n := n) (U := U) (some i)

theorem extDerivT_eq :
    extDerivT k n U = DiffExtension.deriv (k := k) (n := n) (U := U) none := by rfl

theorem extDerivX_eq (i : Fin n) :
    extDerivX k n U i = DiffExtension.deriv (k := k) (n := n) (U := U) (some i) := by rfl

/-- The subfield `C_t = { c ∈ U | ∂_t(c) = 0 }` (Notation, `main.tex:492-494`). -/
def constT : Subfield U where
  carrier := { c | extDerivT k n U c = 0 }
  zero_mem' := map_zero _
  one_mem' := Derivation.map_one_eq_zero _
  add_mem' {a b} ha hb := by
    change extDerivT k n U (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change extDerivT k n U (-a) = 0
    rw [map_neg, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change extDerivT k n U (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  inv_mem' {a} ha := by
    change extDerivT k n U a⁻¹ = 0
    rw [derivation_inv, ha, neg_zero, zero_div]

/-- The subfield `C_x = { c ∈ U | ∀ i, ∂_{x_i}(c) = 0 }` (Notation, `main.tex:492-494`). -/
def constX : Subfield U where
  carrier := { c | ∀ i : Fin n, extDerivX k n U i c = 0 }
  zero_mem' _ := map_zero _
  one_mem' _ := Derivation.map_one_eq_zero _
  add_mem' {a b} ha hb i := by
    change extDerivX k n U i (a + b) = 0
    rw [map_add, ha i, hb i, add_zero]
  neg_mem' {a} ha i := by
    change extDerivX k n U i (-a) = 0
    rw [map_neg, ha i, neg_zero]
  mul_mem' {a b} ha hb i := by
    change extDerivX k n U i (a * b) = 0
    rw [Derivation.leibniz, ha i, hb i, smul_zero, smul_zero, add_zero]
  inv_mem' {a} ha i := by
    change extDerivX k n U i a⁻¹ = 0
    rw [derivation_inv, ha i, neg_zero, zero_div]

/-- The total constant subfield `C = C_t ∩ C_x`. -/
def constTX : Subfield U := constT k n U ⊓ constX k n U

theorem mem_constT_iff (c : U) : c ∈ constT k n U ↔ extDerivT k n U c = 0 := Iff.rfl

theorem mem_constX_iff (c : U) : c ∈ constX k n U ↔ ∀ i : Fin n, extDerivX k n U i c = 0 :=
  Iff.rfl

theorem mem_constTX_iff (c : U) : c ∈ constTX k n U ↔ c ∈ constT k n U ∧ c ∈ constX k n U :=
  Iff.rfl

/-- `extDerivX i` preserves `C_t`. -/
theorem extDerivX_mem_constT (i : Fin n) {c : U} (hc : c ∈ constT k n U) :
    extDerivX k n U i c ∈ constT k n U := by
  change extDerivT k n U (extDerivX k n U i c) = 0
  rw [extDerivT, extDerivX, DiffExtension.deriv_comm, ← extDerivT, hc, map_zero]

/-- `extDerivT` preserves `C_x`. -/
theorem extDerivT_mem_constX {c : U} (hc : c ∈ constX k n U) :
    extDerivT k n U c ∈ constX k n U := by
  intro i
  rw [extDerivT, extDerivX, DiffExtension.deriv_comm, ← extDerivX, hc i, map_zero]

/-- Every element of `k(t)` embeds into `C_x`. -/
theorem ratFuncToParam_mem_constX (f : RatFunc k) :
    algebraMap (ParamRatFunc k n) U (ratFuncToParam k n f) ∈ constX k n U := by
  intro i
  change DiffExtension.deriv (k := k) (n := n) (U := U) (some i) _ = 0
  rw [DiffExtension.deriv_algebraMap]
  change algebraMap (ParamRatFunc k n) U (derivX k n i (ratFuncToParam k n f)) = 0
  rw [derivX_ratFuncToParam, map_zero]

/-- Every element of `k(x₁, …, xₙ)` embeds into `C_t`. -/
theorem xRatFuncToParam_mem_constT (f : FractionRing (MvPolynomial (Fin n) k)) :
    algebraMap (ParamRatFunc k n) U (xRatFuncToParam k n f) ∈ constT k n U := by
  change DiffExtension.deriv (k := k) (n := n) (U := U) none _ = 0
  rw [DiffExtension.deriv_algebraMap]
  change algebraMap (ParamRatFunc k n) U (derivT k n (xRatFuncToParam k n f)) = 0
  rw [derivT_xRatFuncToParam, map_zero]

/-- An element `f ∈ U` is *split* if `f = g * h` with `g ∈ C_t` and `h ∈ C_x`
(Definition, `main.tex:544-550`). -/
def IsSplit (f : U) : Prop :=
  ∃ g ∈ constT k n U, ∃ h ∈ constX k n U, f = g * h

theorem isSplit_iff (f : U) :
    IsSplit k n U f ↔ ∃ g ∈ constT k n U, ∃ h ∈ constX k n U, f = g * h := by rfl

/-- An element `f ∈ U` is *semisplit* if it is a finite sum of split elements
(Definition, `main.tex:544-550`). -/
def IsSemisplit (f : U) : Prop :=
  ∃ (s : ℕ) (g h : Fin s → U),
    (∀ i, g i ∈ constT k n U) ∧ (∀ i, h i ∈ constX k n U) ∧ f = ∑ i, g i * h i

theorem isSemisplit_iff (f : U) :
    IsSemisplit k n U f ↔
      ∃ (s : ℕ) (g h : Fin s → U),
        (∀ i, g i ∈ constT k n U) ∧ (∀ i, h i ∈ constX k n U) ∧ f = ∑ i, g i * h i := by rfl

theorem isSemisplit_of_mem_constT {f : U} (hf : f ∈ constT k n U) : IsSemisplit k n U f :=
  ⟨1, fun _ ↦ f, fun _ ↦ 1, fun _ ↦ hf, fun _ ↦ (constX k n U).one_mem, by simp⟩

theorem isSemisplit_of_mem_constX {f : U} (hf : f ∈ constX k n U) : IsSemisplit k n U f :=
  ⟨1, fun _ ↦ 1, fun _ ↦ f, fun _ ↦ (constT k n U).one_mem, fun _ ↦ hf, by simp⟩

/-- The subring of semisplit elements of `U`. -/
def semisplitSubring : Subring U where
  carrier := { f | IsSemisplit k n U f }
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  one_mem' := ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ (constT k n U).one_mem,
    fun _ ↦ (constX k n U).one_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s₁, g₁, h₁, hg₁, hh₁, rfl⟩ ⟨s₂, g₂, h₂, hg₂, hh₂, rfl⟩
    refine ⟨s₁ + s₂, Fin.append g₁ g₂, Fin.append h₁ h₂, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ by simpa using hg₁ j) (fun j ↦ by simpa using hg₂ j) i
    · intro i
      refine Fin.addCases (fun j ↦ by simpa using hh₁ j) (fun j ↦ by simpa using hh₂ j) i
    · rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp
  neg_mem' := by
    rintro _ ⟨s, g, h, hg, hh, rfl⟩
    refine ⟨s, fun i ↦ -g i, h, fun i ↦ (constT k n U).neg_mem (hg i), hh, ?_⟩
    simp [Finset.sum_neg_distrib]
  mul_mem' := by
    rintro _ _ ⟨s₁, g₁, h₁, hg₁, hh₁, rfl⟩ ⟨s₂, g₂, h₂, hg₂, hh₂, rfl⟩
    let e := (finProdFinEquiv (m := s₁) (n := s₂)).symm
    refine ⟨s₁ * s₂, fun i ↦ g₁ (e i).1 * g₂ (e i).2, fun i ↦ h₁ (e i).1 * h₂ (e i).2,
      fun i ↦ (constT k n U).mul_mem (hg₁ _) (hg₂ _),
      fun i ↦ (constX k n U).mul_mem (hh₁ _) (hh₂ _), ?_⟩
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Equiv.sum_comp e (fun p : Fin s₁ × Fin s₂ ↦ g₁ p.1 * h₁ p.1 * (g₂ p.2 * h₂ p.2))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

theorem mem_semisplitSubring_iff (f : U) :
    f ∈ semisplitSubring k n U ↔ IsSemisplit k n U f := Iff.rfl

/-- `extDerivT` preserves semisplit elements. -/
theorem extDerivT_isSemisplit {f : U} (hf : IsSemisplit k n U f) :
    IsSemisplit k n U (extDerivT k n U f) := by
  rcases hf with ⟨s, g, h, hg, hh, rfl⟩
  refine ⟨s, g, fun i ↦ extDerivT k n U (h i), hg, fun i ↦ extDerivT_mem_constX k n U (hh i), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, hg i, smul_zero, add_zero, smul_eq_mul]

/-- `extDerivX j` preserves semisplit elements. -/
theorem extDerivX_isSemisplit (j : Fin n) {f : U} (hf : IsSemisplit k n U f) :
    IsSemisplit k n U (extDerivX k n U j f) := by
  rcases hf with ⟨s, g, h, hg, hh, rfl⟩
  refine ⟨s, fun i ↦ extDerivX k n U j (g i), h, fun i ↦ extDerivX_mem_constT k n U j (hg i),
    hh, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, hh i j, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- Linear disjointness of `C_t` and `C_x` over `C = C_t ∩ C_x`: any family of elements of `C_x`
that is linearly independent over `C` remains linearly independent over `C_t`. -/
theorem linearIndependent_constX_over_constT {ι : Type*} {h : ι → U}
    (hh : ∀ i, h i ∈ constX k n U)
    (hind : LinearIndependent (constTX k n U) h) :
    LinearIndependent (constT k n U) h := by
  classical
  rw [linearIndependent_iff'] at hind ⊢
  intro s
  induction hcard : s.card using Nat.strongRecOn generalizing s with
  | ind m ih =>
    intro g hsum i his
    by_contra hgi
    let s' := s.filter (fun j ↦ g j ≠ 0)
    have his' : i ∈ s' := Finset.mem_filter.mpr ⟨his, hgi⟩
    have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
    by_cases hlt : s'.card < s.card
    · have hsum' : ∑ j ∈ s', g j • h j = 0 := by
        have hsub : ∑ j ∈ s', g j • h j = ∑ j ∈ s, g j • h j := by
          refine Finset.sum_subset hs'_sub fun j hj hjn ↦ ?_
          have hj0 : g j = 0 := by
            by_contra hne
            exact hjn (Finset.mem_filter.mpr ⟨hj, hne⟩)
          simp [hj0]
        rw [hsub, hsum]
      exact hgi (ih s'.card (by omega) s' rfl g hsum' i his')
    · let a : ι → constT k n U := fun j ↦ g j / g i
      have hai : a i = 1 := div_self hgi
      have hsum_a : ∑ j ∈ s, (a j : U) * h j = 0 := by
        have hmul := congrArg (fun x : U ↦ ((g i : U)⁻¹) * x) hsum
        simp only [mul_zero, Finset.mul_sum] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ((g j : U) / (g i : U)) * h j = (g i : U)⁻¹ * ((g j : U) * h j)
        ring
      have hderiv_zero : ∀ l : Fin n, ∀ j ∈ s, extDerivX k n U l (a j : U) = 0 := by
        intro l
        have hdl := congrArg (extDerivX k n U l) hsum_a
        rw [map_zero, map_sum] at hdl
        have hdl' : ∑ j ∈ s.erase i,
            (⟨extDerivX k n U l (a j : U), extDerivX_mem_constT k n U l (a j).prop⟩ :
              constT k n U) • h j = 0 := by
          rw [← hdl, ← Finset.add_sum_erase _ _ his]
          have hi0 : extDerivX k n U l ((a i : U) * h i) = 0 := by
            rw [hai, Subfield.coe_one, one_mul, hh i l]
          rw [hi0, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Derivation.leibniz, hh j l, smul_zero, zero_add, smul_eq_mul, mul_comm]
          rfl
        have herase_card : (s.erase i).card < m := by
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, his⟩
          rw [Finset.card_erase_of_mem his]; omega
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hai, Subfield.coe_one, Derivation.map_one_eq_zero]
        · have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
          have h0 := ih (s.erase i).card herase_card (s.erase i) rfl
            (fun j ↦ ⟨extDerivX k n U l (a j : U), extDerivX_mem_constT k n U l (a j).prop⟩)
            hdl' j hj'
          exact congrArg Subtype.val h0
      let aC : ι → constTX k n U := fun j ↦
        if hj : j ∈ s then ⟨(a j : U), (a j).prop, fun l ↦ hderiv_zero l j hj⟩ else 0
      have hsum_C : ∑ j ∈ s, aC j • h j = 0 := by
        rw [← hsum_a]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [aC, hj, Subfield.smul_def]
      have haCi : aC i = 0 := hind s aC hsum_C i his
      have : (a i : U) = 0 := by
        have := congrArg Subtype.val haCi
        simpa [aC, his] using this
      rw [hai, Subfield.coe_one] at this
      exact one_ne_zero this

private lemma deriv_natCast_mul_iter {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (r : ℕ) (a : F) (t : ℕ) :
    (D : F → F)^[t] ((r : F) * a) = (r : F) * (D : F → F)^[t] a := by
  induction t with
  | zero => rfl
  | succ t iht =>
    rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply',
      Derivation.leibniz]
    have hr : D (r : F) = 0 := by
      rw [← nsmul_one, map_nsmul, Derivation.map_one_eq_zero, smul_zero]
    rw [hr, smul_zero, add_zero, smul_eq_mul]

/-- Monomials in `x₁, …, xₙ` (viewed in `U`) are linearly independent over `C = C_t ∩ C_x`
(in characteristic zero). -/
theorem linearIndependent_xMonomials_over_constTX [CharZero k] :
    LinearIndependent (constTX k n U)
      (fun α : Fin n →₀ ℕ ↦ ∏ i : Fin n,
        (algebraMap (ParamRatFunc k n) U (varX k n i)) ^ (α i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum α hα
  by_contra hcα
  let s' := s.filter (fun β ↦ c β ≠ 0)
  have hs'_ne : s'.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hα, hcα⟩⟩
  obtain ⟨α₀, hα₀s', hα₀max⟩ := Finset.exists_max_image s' (fun β ↦ ∑ i : Fin n, β i) hs'_ne
  have hderiv_pow : ∀ (i : Fin n) (m : ℕ) (x : U),
      extDerivX k n U i x = 1 →
      (extDerivX k n U i)^[m] (x ^ m) = (m.factorial : U) := by
    intro i m x hx
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : extDerivX k n U i (x ^ (m + 1)) = ((m + 1 : ℕ) : U) * x ^ m := by
        rw [Derivation.leibniz_pow, hx]
        simp [smul_eq_mul]
      rw [Function.iterate_succ_apply, hstep, deriv_natCast_mul_iter, ih,
        Nat.factorial_succ, Nat.cast_mul]
  have hderiv_pow_lt : ∀ (i : Fin n) (m d : ℕ) (x : U),
      extDerivX k n U i x = 1 → d < m →
      (extDerivX k n U i)^[m] (x ^ d) = 0 := by
    intro i m
    induction m with
    | zero => intro d _ _ hlt; omega
    | succ m ih =>
      intro d x hx hlt
      cases d with
      | zero =>
        rw [pow_zero, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
        clear ih hlt hx
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
      | succ d =>
        have hstep : extDerivX k n U i (x ^ (d + 1)) = ((d + 1 : ℕ) : U) * x ^ d := by
          rw [Derivation.leibniz_pow, hx]
          simp [smul_eq_mul]
        rw [Function.iterate_succ_apply, hstep, deriv_natCast_mul_iter, ih d x hx (by omega),
          mul_zero]
  let D : (Fin n →₀ ℕ) → U → U := fun γ u ↦
    (List.finRange n).foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) u
  have hD_add : ∀ γ u v, D γ (u + v) = D γ u + D γ v := by
    intro γ
    have hfold : ∀ (l : List (Fin n)) (u v : U),
        l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) (u + v) =
          l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) u +
            l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) v := by
      intro l
      induction l with
      | nil => intro u v; rfl
      | cons i l ih =>
        intro u v
        simp only [List.foldl_cons]
        have hiter : ∀ t (a b : U),
            (extDerivX k n U i)^[t] (a + b) =
              (extDerivX k n U i)^[t] a + (extDerivX k n U i)^[t] b := by
          intro t; induction t with
          | zero => intro _ _; rfl
          | succ t iht => intro a b; simp [Function.iterate_succ_apply', iht]
        rw [hiter, ih]
    exact hfold (List.finRange n)
  have hD_zero : ∀ γ, D γ 0 = 0 := by
    intro γ
    have hfold : ∀ (l : List (Fin n)),
        l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.foldl_cons]
        have hiter : ∀ t, (extDerivX k n U i)^[t] (0 : U) = 0 := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => simp [Function.iterate_succ_apply', iht]
        rw [hiter, ih]
    exact hfold (List.finRange n)
  have hD_const : ∀ γ (a : constTX k n U) (u : U),
      D γ ((a : U) * u) = (a : U) * D γ u := by
    intro γ a
    have hfold : ∀ (l : List (Fin n)) (u : U),
        l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) ((a : U) * u) =
          (a : U) * l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc) u := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons i l ih =>
        intro u
        simp only [List.foldl_cons]
        have hiter : ∀ t (v : U),
            (extDerivX k n U i)^[t] ((a : U) * v) = (a : U) * (extDerivX k n U i)^[t] v := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro v
            rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply',
              Derivation.leibniz, a.prop.2 i, smul_zero, add_zero, smul_eq_mul]
        rw [hiter, ih]
    exact hfold (List.finRange n)
  have hD_sum : ∀ (γ : Fin n →₀ ℕ) (t : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → U),
      D γ (∑ j ∈ t, f j) = ∑ j ∈ t, D γ (f j) := by
    intro γ t f
    induction t using Finset.induction with
    | empty => simp [hD_zero]
    | insert a t ha iht => rw [Finset.sum_insert ha, hD_add, iht, Finset.sum_insert ha]
  have hD_monomial : ∀ (γ β : Fin n →₀ ℕ),
      (∀ i, β i = γ i) ∨ (∃ i, β i < γ i) →
      D γ (∏ j : Fin n, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) =
        if β = γ then ∏ j : Fin n, ((γ j).factorial : U) else 0 := by
    intro γ β hcase
    have hvar : ∀ (i j : Fin n),
        extDerivX k n U i (algebraMap (ParamRatFunc k n) U (varX k n j)) =
          if j = i then 1 else 0 := by
      intro i j
      change DiffExtension.deriv (k := k) (n := n) (U := U) (some i) _ = _
      rw [DiffExtension.deriv_algebraMap]
      change algebraMap (ParamRatFunc k n) U (derivX k n i (varX k n j)) = _
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, derivX_varX_of_ne k n hij]
    have hstep_mon : ∀ (l : List (Fin n)) (S : Finset (Fin n)),
        l.Nodup → (∀ i ∈ l, i ∈ S) →
        l.foldl (fun acc i ↦ (extDerivX k n U i)^[γ i] acc)
          (∏ j ∈ S, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) =
        (∏ j ∈ l.toFinset,
          (extDerivX k n U j)^[γ j]
            ((algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j))) *
        (∏ j ∈ S \ l.toFinset,
          (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) := by
      intro l
      induction l with
      | nil => intro S _ _; simp
      | cons i l ih =>
        intro S hnodup hsub
        rw [List.nodup_cons] at hnodup
        have hiS : i ∈ S := hsub i (List.mem_cons_self ..)
        have hlS : ∀ j ∈ l, j ∈ S.erase i := fun j hj ↦
          Finset.mem_erase.mpr ⟨fun hji ↦ hnodup.1 (hji ▸ hj), hsub j (List.mem_cons_of_mem i hj)⟩
        have hsplit : ∏ j ∈ S, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j) =
            (algebraMap (ParamRatFunc k n) U (varX k n i)) ^ (β i) *
            ∏ j ∈ S.erase i, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j) :=
          (Finset.mul_prod_erase S _ hiS).symm
        have hconst_erase : ∀ t (v : U),
            (extDerivX k n U i)^[t]
              (v * ∏ j ∈ S.erase i, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) =
            (extDerivX k n U i)^[t] v *
              ∏ j ∈ S.erase i, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j) := by
          have hkill_prod : extDerivX k n U i
              (∏ j ∈ S.erase i, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) = 0 := by
            have hkill_f : ∀ T : Finset (Fin n), i ∉ T →
                extDerivX k n U i
                  (∏ j ∈ T, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) = 0 := by
              intro T
              induction T using Finset.induction with
              | empty => intro _; simp
              | insert a T ha ihT =>
                intro hiT
                have hai : a ≠ i := fun h ↦ hiT (h ▸ Finset.mem_insert_self a T)
                rw [Finset.prod_insert ha, Derivation.leibniz,
                  ihT (fun h ↦ hiT (Finset.mem_insert_of_mem h)), smul_zero, zero_add,
                  Derivation.leibniz_pow, hvar i a, ite_eq_right_iff.mpr (fun h ↦ absurd h hai)]
                simp
            exact hkill_f (S.erase i) (Finset.notMem_erase i S)
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro v
            rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply',
              Derivation.leibniz, hkill_prod, smul_zero, zero_add, smul_eq_mul, mul_comm]
        simp only [List.foldl_cons]
        rw [hsplit, hconst_erase]
        have hkill_l : ∀ j ∈ l, extDerivX k n U j
            ((extDerivX k n U i)^[γ i]
              ((algebraMap (ParamRatFunc k n) U (varX k n i)) ^ (β i))) = 0 := by
          intro j hj
          have hji : j ≠ i := fun h ↦ hnodup.1 (h ▸ hj)
          have hcomm_iter : ∀ t (v : U),
              extDerivX k n U j ((extDerivX k n U i)^[t] v) =
                (extDerivX k n U i)^[t] (extDerivX k n U j v) := by
            intro t; induction t with
            | zero => intro _; rfl
            | succ t iht =>
              intro v
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                extDerivX, extDerivX, DiffExtension.deriv_comm, ← extDerivX, ← extDerivX, iht]
          rw [hcomm_iter, Derivation.leibniz_pow, hvar j i,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm)]
          simp only [smul_zero]
          clear hcomm_iter
          induction (γ i) with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, map_zero]
        have hfold_mul : ∀ (c0 : U), (∀ j ∈ l, extDerivX k n U j c0 = 0) → ∀ (v : U),
            l.foldl (fun acc j ↦ (extDerivX k n U j)^[γ j] acc) (c0 * v) =
              c0 * l.foldl (fun acc j ↦ (extDerivX k n U j)^[γ j] acc) v := by
          clear ih hsplit hconst_erase hkill_l hnodup hlS hiS hsub S
          intro c0 hc0
          induction l with
          | nil => intro _; rfl
          | cons j l' ihl' =>
            intro v
            simp only [List.foldl_cons]
            have hiter : ∀ t (w : U),
                (extDerivX k n U j)^[t] (c0 * w) = c0 * (extDerivX k n U j)^[t] w := by
              intro t; induction t with
              | zero => intro _; rfl
              | succ t iht =>
                intro w
                rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply',
                  Derivation.leibniz, hc0 j (List.mem_cons_self ..), smul_zero, add_zero,
                  smul_eq_mul]
            rw [hiter, ihl' (fun a ha ↦ hc0 a (List.mem_cons_of_mem j ha))]
        rw [hfold_mul _ hkill_l, ih (S.erase i) hnodup.2 hlS]
        have hto : (i :: l).toFinset = insert i l.toFinset := List.toFinset_cons
        have hi_not : i ∉ l.toFinset := by simpa using hnodup.1
        have hsdiff : S \ insert i l.toFinset = S.erase i \ l.toFinset := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
        rw [hto, Finset.prod_insert hi_not, hsdiff, mul_assoc]
    have hmain := hstep_mon (List.finRange n) Finset.univ (List.nodup_finRange n)
      (fun _ _ ↦ Finset.mem_univ _)
    have hto : (List.finRange n).toFinset = Finset.univ := by
      ext j; simp
    rw [hto, Finset.sdiff_self, Finset.prod_empty, mul_one] at hmain
    change (List.finRange n).foldl _ _ = _
    rw [hmain]
    rcases hcase with heq | ⟨i, hlt⟩
    · have hβγ : β = γ := Finsupp.ext heq
      subst hβγ
      simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact hderiv_pow j (β j) _ (by simpa using hvar j j)
    · have hne : β ≠ γ := fun h ↦ by subst h; exact lt_irrefl _ hlt
      simp only [hne, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact hderiv_pow_lt i (γ i) (β i) _ (by simpa using hvar i i) hlt
  have hd0 := congrArg (D α₀) hsum
  rw [hD_zero, hD_sum α₀ s] at hd0
  have hterm : ∀ β ∈ s,
      D α₀ (c β • ∏ j : Fin n, (algebraMap (ParamRatFunc k n) U (varX k n j)) ^ (β j)) =
        if β = α₀ then (c α₀ : U) * ∏ j : Fin n, ((α₀ j).factorial : U) else 0 := by
    intro β hβ
    rw [Subfield.smul_def, smul_eq_mul, hD_const]
    by_cases hcb : c β = 0
    · by_cases hβα : β = α₀
      · subst hβα; exfalso; exact (Finset.mem_filter.mp hα₀s').2 hcb
      · rw [hcb, Subfield.coe_zero, zero_mul]
        simp [hβα]
    · have hβs' : β ∈ s' := Finset.mem_filter.mpr ⟨hβ, hcb⟩
      have hle : ∑ j : Fin n, β j ≤ ∑ j : Fin n, α₀ j := hα₀max β hβs'
      have hcase : (∀ j, β j = α₀ j) ∨ (∃ j, β j < α₀ j) := by
        by_contra hnot
        push Not at hnot
        obtain ⟨⟨j₀, hj₀⟩, hge⟩ := hnot
        have hlt : α₀ j₀ < β j₀ := lt_of_le_of_ne (hge j₀) (Ne.symm hj₀)
        have hsum_lt : ∑ j : Fin n, α₀ j < ∑ j : Fin n, β j :=
          Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨j₀, Finset.mem_univ j₀, hlt⟩
        omega
      rw [hD_monomial α₀ β hcase]
      split_ifs with h
      · subst h; rfl
      · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s α₀] at hd0
  simp only [(Finset.mem_filter.mp hα₀s').1, ↓reduceIte] at hd0
  have hc0 : (c α₀ : U) ≠ 0 := by
    intro h0
    exact (Finset.mem_filter.mp hα₀s').2 (Subtype.ext h0)
  have hfac : (∏ j : Fin n, ((α₀ j).factorial : U)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
      have hk : ((α₀ j).factorial : k) = 0 := (algebraMap k U).injective (by simpa using h0)
      exact Nat.factorial_ne_zero (α₀ j) (Nat.cast_eq_zero.mp hk)
  exact mul_ne_zero hc0 hfac hd0

end DiffExtension

end Papers.arxiv_2101_06576
