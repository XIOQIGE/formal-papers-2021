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

public import Papers.arxiv_2101_06576.Separability

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Semisplit Rational Functions in `k(x₁, …, xₙ)(t)` (`main.tex:687`)

This module formalizes the bridge between `K = k(t, x₁, …, xₙ)` and `k(x₁, …, xₙ)(t)` together
with the rational-function semisplitness criteria used in Section 4.2 (`main.tex:687, 712, 735`)
of `main.tex` (`arXiv:2101.06576`):
- `XRatFunc k n := FractionRing (MvPolynomial (Fin n) k)`, `xVarX`, `xPolyToParam`,
  `exists_coprime_monic_xPoly_div`, and `derivXRatFunc`.
- `monic_irreducible_mem_polyK_of_dvd_map` and `not_ann_diffOpT_of_non_split_pole`: no nonzero
  operator in `k(t)⟨∂_t⟩` annihilates a rational function with a non-split irreducible pole.
- **Semisplit rational function characterization** (`isSemisplit_paramRatFunc_iff`,
  `isSemisplit_paramRatFunc_split_decomp`, `isSemisplit_linearCombination_iff_rem_zero`,
  `main.tex:687`): a reduced rational function `p / q ∈ k(x)(t)` (`q` monic) is semisplit iff
  `q ∈ k[t]`, and a `k(x)`-linear combination of vectors `v_i / (q₁ q₂)` is semisplit iff the
  remainders modulo the non-split factor `q₁` cancel.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section SemisplitRatFunc

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- The parameter rational function field `k(x₁, …, xₙ)`. -/
abbrev XRatFunc := FractionRing (MvPolynomial (Fin n) k)

private lemma charZero_xRatFunc : CharZero (XRatFunc k n) :=
  ⟨fun a b h ↦ Nat.cast_injective (R := k)
    ((algebraMap k (XRatFunc k n)).injective (by simpa only [map_natCast] using h))⟩

/-- The coordinate `x_i` inside `k(x₁, …, xₙ)`. -/
def xVarX (i : Fin n) : XRatFunc k n :=
  ((mem_range_xRatFuncToParam_iff_derivT_eq_zero k n (varX k n i)).mpr (derivT_varX k n i)).choose

@[simp]
theorem xRatFuncToParam_xVarX (i : Fin n) : xRatFuncToParam k n (xVarX k n i) = varX k n i :=
  ((mem_range_xRatFuncToParam_iff_derivT_eq_zero k n (varX k n i)).mpr
    (derivT_varX k n i)).choose_spec

/-- Evaluation homomorphism `k(x₁, …, xₙ)[t] ↪ K = k(t, x₁, …, xₙ)` sending `t ↦ varT`. -/
def xPolyToParam : Polynomial (XRatFunc k n) →+* ParamRatFunc k n :=
  Polynomial.eval₂RingHom (xRatFuncToParam k n).toRingHom (varT k n)

omit [CharZero k] in
@[simp]
theorem xPolyToParam_C (a : XRatFunc k n) :
    xPolyToParam k n (Polynomial.C a) = xRatFuncToParam k n a := by
  simp [xPolyToParam]

omit [CharZero k] in
@[simp]
theorem xPolyToParam_X : xPolyToParam k n Polynomial.X = varT k n := by
  simp [xPolyToParam]

omit [CharZero k] in
theorem xPolyToParam_map_algebraMap (q₀ : Polynomial k) :
    xPolyToParam k n (q₀.map (algebraMap k (XRatFunc k n))) =
      ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q₀) := by
  induction q₀ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      xPolyToParam_C, xPolyToParam_X, AlgHom.commutes, ratFuncToParam_algebraMap,
      polyTToParam_monomial, map_mul, map_pow, ← varT_eq,
      IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n),
      MvPolynomial.algebraMap_eq]

/-- View `k[t, x₁, …, xₙ]` inside `k(x₁, …, xₙ)[t]`. -/
def paramPolyToXPoly : ParamPoly k n →+* Polynomial (XRatFunc k n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k (XRatFunc k n))) fun v ↦
    match v with
    | none => Polynomial.X
    | some i => Polynomial.C (xVarX k n i)

theorem xPolyToParam_paramPolyToXPoly (p : ParamPoly k n) :
    xPolyToParam k n (paramPolyToXPoly k n p) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    dsimp only [paramPolyToXPoly]
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, xPolyToParam_C, AlgHom.commutes,
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n)]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    cases v with
    | none =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      simp [paramPolyToXPoly, varT_eq, polyT_eq]
    | some i =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      simp [paramPolyToXPoly, varX_eq, polyX_eq]

theorem xPolyToParam_injective : Function.Injective (xPolyToParam k n) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hfrac : ∀ i : ℕ, ∃ a b : MvPolynomial (Fin n) k, b ≠ 0 ∧
      p.coeff i = algebraMap (MvPolynomial (Fin n) k) (XRatFunc k n) a /
        algebraMap (MvPolynomial (Fin n) k) (XRatFunc k n) b := by
    intro i
    obtain ⟨a, b, hb, heq⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin n) k) (p.coeff i)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, heq.symm⟩
  choose a b hb_ne hfrac_eq using hfrac
  let r : MvPolynomial (Fin n) k := ∏ i ∈ p.support, b i
  have hr_ne : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb_ne i
  have hrmul_x : ∀ i : ℕ, xRatFuncToParam k n
      (algebraMap (MvPolynomial (Fin n) k) (XRatFunc k n) r * p.coeff i) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n)
        (if hi : i ∈ p.support then
          polyXToParam k n (a i * ∏ j ∈ p.support.erase i, b j) else 0) := by
    intro i
    split_ifs with hi
    · rw [map_mul, xRatFuncToParam_algebraMap, hfrac_eq i, map_div₀,
        xRatFuncToParam_algebraMap, xRatFuncToParam_algebraMap]
      have hprod : r = b i * ∏ j ∈ p.support.erase i, b j :=
        (Finset.mul_prod_erase p.support b hi).symm
      have hbi_ne : algebraMap (ParamPoly k n) (ParamRatFunc k n) (polyXToParam k n (b i)) ≠ 0 := by
        intro h0
        have h1 : polyXToParam k n (b i) = 0 :=
          FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
            (h0.trans (map_zero (algebraMap (ParamPoly k n) (ParamRatFunc k n))).symm)
        exact hb_ne i (polyXToParam_injective k n (h1.trans (map_zero (polyXToParam k n)).symm))
      rw [hprod, map_mul, map_mul, map_mul, map_mul]
      field_simp [hbi_ne]
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero, map_zero]
  let q' : ParamPoly k n :=
    ∑ i ∈ p.support,
      polyXToParam k n (a i * ∏ j ∈ p.support.erase i, b j) * polyT k n ^ i
  have hq'_zero : q' = 0 := by
    apply FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
    rw [map_zero]
    have heq : algebraMap (ParamPoly k n) (ParamRatFunc k n) q' =
        xRatFuncToParam k n (algebraMap (MvPolynomial (Fin n) k) (XRatFunc k n) r) *
          xPolyToParam k n p := by
      dsimp only [q']
      conv_rhs => rw [p.as_sum_support]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (xPolyToParam k n),
        map_pow (xPolyToParam k n), xPolyToParam_C, xPolyToParam_X,
        ← mul_assoc, ← map_mul, hrmul_x i]
      simp only [hi, ↓reduceDIte, map_mul, map_pow, varT_eq]
    rw [heq, hp, mul_zero]
  -- Extract each coefficient of `t^i` from `q' = 0` via `pderiv_none` / `Finsupp`
  have hvars : ∀ g : MvPolynomial (Fin n) k, none ∉ (polyXToParam k n g).vars := by
    intro g hmem
    have h1 := derivT_xRatFuncToParam k n (algebraMap (MvPolynomial (Fin n) k) (XRatFunc k n) g)
    rw [xRatFuncToParam_algebraMap, derivT_algebraMap] at h1
    have hp0 : MvPolynomial.pderiv none (polyXToParam k n g) = 0 :=
      FaithfulSMul.algebraMap_injective _ _ (h1.trans (map_zero _).symm)
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm, hmn⟩ := hmem
    have hmpos : 0 < m none := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmn)
    let m' := m - Finsupp.single none 1
    have hmeq : m' + Finsupp.single none 1 = m := by
      ext v; cases v with
      | none => simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      | some j => simp [m']
    have hc := congrArg (fun h : ParamPoly k n ↦ h.coeff m') hp0
    rw [MvPolynomial.coeff_pderiv, hmeq, AddMonoidAlgebra.coeff_zero] at hc
    have hne1 : (polyXToParam k n g).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hne2 : ((m' none : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' none)
    exact mul_ne_zero hne1 hne2 hc
  have hcoeff_none : ∀ (f : MvPolynomial (Fin n) k) (i : ℕ) (e : Option (Fin n) →₀ ℕ),
      (polyXToParam k n f * polyT k n ^ i).coeff e ≠ 0 → e none = i := by
    intro f i e hne
    rw [polyT_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul] at hne
    obtain ⟨⟨e₁, e₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hesum : e₁ + e₂ = e := Finset.mem_antidiagonal.mp hmem
    have he₂ : e₂ = Finsupp.single none i := by
      by_contra hne2
      simp only [MvPolynomial.coeff_monomial, Ne.symm hne2, ↓reduceIte, mul_zero] at hterm
      exact hterm rfl
    have he₁_none : e₁ none = 0 := by
      by_contra hne1
      have h1 : (polyXToParam k n f).coeff e₁ ≠ 0 := left_ne_zero_of_mul hterm
      exact hvars f ((MvPolynomial.mem_vars_iff_mem_support _).mpr
        ⟨e₁, Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr hne1⟩)
    rw [← hesum, Finsupp.add_apply, he₁_none, zero_add, he₂, Finsupp.single_eq_same]
  have hmul_pow : ∀ (f : ParamPoly k n) (j : ℕ) (e : Option (Fin n) →₀ ℕ),
      (f * polyT k n ^ j).coeff (e + Finsupp.single none j) = f.coeff e := by
    intro f j
    induction j with
    | zero => intro e; simp
    | succ j ih =>
      intro e
      rw [pow_succ, ← mul_assoc, polyT_eq,
        show e + Finsupp.single none (j + 1) = (e + Finsupp.single none j) + Finsupp.single none 1
          by ext v; cases v <;> simp; omega,
        MvPolynomial.coeff_mul_X, ← polyT_eq, ih]
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i ∈ p.support
  · have hterm_zero : polyXToParam k n (a i * ∏ j ∈ p.support.erase i, b j) = 0 := by
      apply MvPolynomial.ext
      intro e
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases he : e none = 0
      · have hcoeff := congrArg
            (fun h : ParamPoly k n ↦ h.coeff (e + Finsupp.single none i)) hq'_zero
        rw [AddMonoidAlgebra.coeff_zero] at hcoeff
        dsimp only [q'] at hcoeff
        rw [MvPolynomial.coeff_sum] at hcoeff
        have hsum_single : ∑ j ∈ p.support,
            (polyXToParam k n (a j * ∏ l ∈ p.support.erase j, b l) * polyT k n ^ j).coeff
              (e + Finsupp.single none i) =
            (polyXToParam k n (a i * ∏ l ∈ p.support.erase i, b l) * polyT k n ^ i).coeff
              (e + Finsupp.single none i) := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            by_contra hne
            have hnone := hcoeff_none _ j _ hne
            simp only [Finsupp.add_apply, he, zero_add, Finsupp.single_eq_same] at hnone
            exact hji hnone.symm
          · intro hnot; exact absurd hi hnot
        rw [hsum_single, hmul_pow] at hcoeff
        exact hcoeff
      · by_contra hne
        exact hvars _ ((MvPolynomial.mem_vars_iff_mem_support _).mpr
          ⟨e, Finsupp.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr he⟩)
    have hai0 : a i = 0 :=
      (mul_eq_zero.mp
        (polyXToParam_injective k n (hterm_zero.trans (map_zero _).symm))).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb_ne j)
    rw [hfrac_eq i, hai0, map_zero, zero_div]
  · exact Polynomial.notMem_support_iff.mp hi

/-- Every element of `K = k(t, x₁, …, xₙ)` admits a reduced representation `p / q` in
`k(x₁, …, xₙ)[t]` with `q` monic and `IsCoprime p q`. -/
theorem exists_coprime_monic_xPoly_div (f : ParamRatFunc k n) :
    ∃ p q : Polynomial (XRatFunc k n),
      q.Monic ∧ IsCoprime p q ∧ f = xPolyToParam k n p / xPolyToParam k n q := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ParamPoly k n) f
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let p₀ : Polynomial (XRatFunc k n) := paramPolyToXPoly k n a
  let q₀ : Polynomial (XRatFunc k n) := paramPolyToXPoly k n b
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    apply hb_ne
    apply FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
    rw [← xPolyToParam_paramPolyToXPoly k n b, show paramPolyToXPoly k n b = q₀ from rfl, h0,
      map_zero, map_zero]
  let g := EuclideanDomain.gcd p₀ q₀
  have hg_ne : g ≠ 0 := fun h0 ↦ hq₀_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p₀ q₀))
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hq₀_ne (by rw [hq₁, h0, mul_zero])
  have hcop₁ : IsCoprime p₁ q₁ := by
    let u₀ := EuclideanDomain.gcdA p₀ q₀
    let v₀ := EuclideanDomain.gcdB p₀ q₀
    have hbez : g = p₀ * u₀ + q₀ * v₀ := EuclideanDomain.gcd_eq_gcd_ab p₀ q₀
    refine ⟨u₀, v₀, ?_⟩
    have hmul : g * (u₀ * p₁ + v₀ * q₁) = g * 1 := by
      calc g * (u₀ * p₁ + v₀ * q₁)
          = (g * p₁) * u₀ + (g * q₁) * v₀ := by ring
        _ = p₀ * u₀ + q₀ * v₀ := by rw [← hp₁, ← hq₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  let c : XRatFunc k n := q₁.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne
  let p : Polynomial (XRatFunc k n) := Polynomial.C c⁻¹ * p₁
  let q : Polynomial (XRatFunc k n) := Polynomial.C c⁻¹ * q₁
  have hq_mon : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hc_ne
  have hcop : IsCoprime p q := by
    obtain ⟨u, v, huv⟩ := hcop₁
    refine ⟨Polynomial.C c * u, Polynomial.C c * v, ?_⟩
    dsimp only [p, q]
    calc Polynomial.C c * u * (Polynomial.C c⁻¹ * p₁) +
          Polynomial.C c * v * (Polynomial.C c⁻¹ * q₁)
        = (Polynomial.C c * Polynomial.C c⁻¹) * (u * p₁ + v * q₁) := by ring
      _ = 1 := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, huv, mul_one]
  refine ⟨p, q, hq_mon, hcop, ?_⟩
  rw [← xPolyToParam_paramPolyToXPoly k n a, ← xPolyToParam_paramPolyToXPoly k n b]
  change xPolyToParam k n p₀ / xPolyToParam k n q₀ = xPolyToParam k n p / xPolyToParam k n q
  have hp₁' : p₀ = g * p₁ := hp₁
  have hq₁' : q₀ = g * q₁ := hq₁
  rw [hp₁', hq₁', map_mul, map_mul]
  dsimp only [p, q]
  rw [map_mul, map_mul, xPolyToParam_C]
  have hgx_ne : xPolyToParam k n g ≠ 0 := fun h0 ↦
    hg_ne (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
  have hcx_ne : xRatFuncToParam k n c⁻¹ ≠ 0 := fun h0 ↦
    inv_ne_zero hc_ne (xRatFuncToParam_injective k n (h0.trans (map_zero _).symm))
  rw [mul_div_mul_left _ _ hgx_ne, mul_div_mul_left _ _ hcx_ne]

omit [CharZero k] in
/-- `xPolyToParam` intertwines `Polynomial.derivative` with `derivT`. -/
theorem derivT_xPolyToParam (p : Polynomial (XRatFunc k n)) :
    derivT k n (xPolyToParam k n p) = xPolyToParam k n p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.derivative_add, map_add, hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, xPolyToParam_C, xPolyToParam_X,
      Derivation.leibniz, derivT_xRatFuncToParam, smul_zero, add_zero, Derivation.leibniz_pow,
      derivT_varT, smul_eq_mul, smul_eq_mul, mul_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, map_mul, xPolyToParam_C, map_mul, map_pow,
      xPolyToParam_X, xPolyToParam_C, map_natCast, nsmul_eq_mul]

private def derivXRatFuncFun (i : Fin n) (a : XRatFunc k n) : XRatFunc k n :=
  ((mem_range_xRatFuncToParam_iff_derivT_eq_zero k n
    (derivX k n i (xRatFuncToParam k n a))).mpr (by
      rw [derivT_eq, derivX_eq, paramDeriv_comm, ← derivT_eq, derivT_xRatFuncToParam,
        map_zero])).choose

private lemma xRatFuncToParam_derivXRatFuncFun (i : Fin n) (a : XRatFunc k n) :
    xRatFuncToParam k n (derivXRatFuncFun k n i a) = derivX k n i (xRatFuncToParam k n a) :=
  ((mem_range_xRatFuncToParam_iff_derivT_eq_zero k n
    (derivX k n i (xRatFuncToParam k n a))).mpr (by
      rw [derivT_eq, derivX_eq, paramDeriv_comm, ← derivT_eq, derivT_xRatFuncToParam,
        map_zero])).choose_spec

/-- Partial derivation `∂_{x_i}` on `k(x₁, …, xₙ)`, obtained by restricting `derivX k n i`. -/
def derivXRatFunc (i : Fin n) : Derivation k (XRatFunc k n) (XRatFunc k n) where
  toFun := derivXRatFuncFun k n i
  map_add' a b := by
    apply xRatFuncToParam_injective k n
    rw [map_add, xRatFuncToParam_derivXRatFuncFun, xRatFuncToParam_derivXRatFuncFun,
      xRatFuncToParam_derivXRatFuncFun, map_add, map_add]
  map_smul' c a := by
    apply xRatFuncToParam_injective k n
    simp only [RingHom.id_apply, map_smul, xRatFuncToParam_derivXRatFuncFun]
    exact (derivX k n i).map_smul c (xRatFuncToParam k n a)
  map_one_eq_zero' := by
    apply xRatFuncToParam_injective k n
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [xRatFuncToParam_derivXRatFuncFun, map_one, map_zero, Derivation.map_one_eq_zero]
  leibniz' a b := by
    apply xRatFuncToParam_injective k n
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [xRatFuncToParam_derivXRatFuncFun, map_add, smul_eq_mul, smul_eq_mul,
      map_mul (xRatFuncToParam k n), map_mul (xRatFuncToParam k n),
      map_mul (xRatFuncToParam k n), xRatFuncToParam_derivXRatFuncFun,
      xRatFuncToParam_derivXRatFuncFun, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem xRatFuncToParam_derivXRatFunc (i : Fin n) (a : XRatFunc k n) :
    xRatFuncToParam k n (derivXRatFunc k n i a) = derivX k n i (xRatFuncToParam k n a) :=
  xRatFuncToParam_derivXRatFuncFun k n i a

@[simp]
theorem derivXRatFunc_xVarX_self (i : Fin n) : derivXRatFunc k n i (xVarX k n i) = 1 := by
  apply xRatFuncToParam_injective k n
  rw [xRatFuncToParam_derivXRatFunc, xRatFuncToParam_xVarX, derivX_varX_self, map_one]

theorem derivXRatFunc_xVarX_of_ne {i j : Fin n} (h : j ≠ i) :
    derivXRatFunc k n i (xVarX k n j) = 0 := by
  apply xRatFuncToParam_injective k n
  rw [xRatFuncToParam_derivXRatFunc, xRatFuncToParam_xVarX, derivX_varX_of_ne k n h, map_zero]

/-- An element of `k(x₁, …, xₙ)` annihilated by all `∂_{x_i}` lies in `k`. -/
theorem xRatFunc_eq_algebraMap_of_derivX_eq_zero (a : XRatFunc k n)
    (ha : ∀ i : Fin n, derivXRatFunc k n i a = 0) :
    ∃ c : k, a = algebraMap k (XRatFunc k n) c := by
  have hall : ∀ v : Option (Fin n), v ∉ (∅ : Set (Option (Fin n))) →
      paramDeriv k n v (xRatFuncToParam k n a) = 0 := by
    intro v _
    cases v with
    | none => rw [← derivT_eq]; exact derivT_xRatFuncToParam k n a
    | some i => rw [← derivX_eq, ← xRatFuncToParam_derivXRatFunc, ha i, map_zero]
  obtain ⟨p, q, hq_ne, hpv, hqv, heq⟩ :=
    exists_fraction_vars_subset k n ∅ (xRatFuncToParam k n a) hall
  have hconst : ∀ f : ParamPoly k n, (∀ v ∈ f.vars, v ∈ (∅ : Set (Option (Fin n)))) →
      f = MvPolynomial.C (f.coeff 0) := by
    intro f hf
    apply MvPolynomial.ext
    intro e
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [MvPolynomial.coeff_C, Ne.symm he0, ↓reduceIte]
      by_contra hne
      obtain ⟨v, hv⟩ : ∃ v : Option (Fin n), e v ≠ 0 := by
        by_contra h; push Not at h; exact he0 (Finsupp.ext h)
      exact hf v ((MvPolynomial.mem_vars_iff_mem_support _).mpr
        ⟨e, Finsupp.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hv⟩)
  have hp_eq := hconst p hpv
  have hq_eq := hconst q hqv
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  apply xRatFuncToParam_injective k n
  rw [heq, AlgHom.commutes, map_div₀,
    IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n) (p.coeff 0),
    IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n) (q.coeff 0),
    MvPolynomial.algebraMap_eq, ← hp_eq, ← hq_eq]

private lemma sum_monomial_coeff {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (m : ℕ) :
    (∑ j ∈ s, Polynomial.monomial j (f j)).coeff m = if m ∈ s then f m else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
    by_cases hm : a = m
    · subst hm; simp [ha]
    · simp [Ne.symm hm]

/-- Coefficientwise derivation `∂_{x_i}` on `k(x₁, …, xₙ)[t]`. -/
private def polyDerivX (i : Fin n) :
    Derivation k (Polynomial (XRatFunc k n)) (Polynomial (XRatFunc k n)) where
  toFun p := ∑ j ∈ p.support, Polynomial.monomial j (derivXRatFunc k n i (p.coeff j))
  map_add' p q := by
    ext m
    have hcoeff : ∀ f : Polynomial (XRatFunc k n),
        (∑ j ∈ f.support, Polynomial.monomial j (derivXRatFunc k n i (f.coeff j))).coeff m =
          derivXRatFunc k n i (f.coeff m) := fun f ↦ by
      rw [sum_monomial_coeff]
      split_ifs with hm
      · rfl
      · rw [Polynomial.notMem_support_iff.mp hm, map_zero]
    rw [Polynomial.coeff_add, hcoeff, hcoeff, hcoeff, Polynomial.coeff_add, map_add]
  map_smul' c p := by
    ext m
    have hcoeff : ∀ f : Polynomial (XRatFunc k n),
        (∑ j ∈ f.support, Polynomial.monomial j (derivXRatFunc k n i (f.coeff j))).coeff m =
          derivXRatFunc k n i (f.coeff m) := fun f ↦ by
      rw [sum_monomial_coeff]
      split_ifs with hm
      · rfl
      · rw [Polynomial.notMem_support_iff.mp hm, map_zero]
    have hsmul : ∀ (r : k) (q : Polynomial (XRatFunc k n)), (r • q).coeff m = r • q.coeff m :=
      fun r q ↦ by simp [Algebra.smul_def]
    simp only [RingHom.id_apply]
    rw [hcoeff (c • p), hsmul, (derivXRatFunc k n i).map_smul, hsmul, hcoeff p]
  map_one_eq_zero' := by
    ext m
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_monomial_coeff, Polynomial.coeff_zero]
    split_ifs with hm
    · by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [Polynomial.coeff_one, hm0]
    · rfl
  leibniz' p q := by
    ext m
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hcoeff : ∀ (f : Polynomial (XRatFunc k n)) (r : ℕ),
        (∑ j ∈ f.support, Polynomial.monomial j (derivXRatFunc k n i (f.coeff j))).coeff r =
          derivXRatFunc k n i (f.coeff r) := fun f r ↦ by
      rw [sum_monomial_coeff]
      split_ifs with hm
      · rfl
      · rw [Polynomial.notMem_support_iff.mp hm, map_zero]
    rw [hcoeff _ m, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add, smul_eq_mul, smul_eq_mul,
      mul_comm q, Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcoeff q x.2, hcoeff p x.1]
    ring

private lemma polyDerivX_coeff (i : Fin n) (p : Polynomial (XRatFunc k n)) (m : ℕ) :
    (polyDerivX k n i p).coeff m = derivXRatFunc k n i (p.coeff m) := by
  change (∑ j ∈ p.support, Polynomial.monomial j (derivXRatFunc k n i (p.coeff j))).coeff m = _
  rw [sum_monomial_coeff]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hm, map_zero]

private lemma polyDerivX_map_algebraMap (i : Fin n) (s : Polynomial k) :
    polyDerivX k n i (s.map (algebraMap k (XRatFunc k n))) = 0 := by
  ext m
  rw [polyDerivX_coeff, Polynomial.coeff_map, Derivation.map_algebraMap, Polynomial.coeff_zero]

/-- In characteristic zero, every monic irreducible factor in `k(x)[t]` of a nonzero polynomial
in `k[t]` already lies in `k[t]`. -/
theorem monic_irreducible_mem_polyK_of_dvd_map
    {r : Polynomial (XRatFunc k n)} (hrmon : r.Monic) (hrirr : Irreducible r)
    {s : Polynomial k} (hs : s ≠ 0)
    (hdvd : r ∣ s.map (algebraMap k (XRatFunc k n))) :
    ∃ r₀ : Polynomial k, r = r₀.map (algebraMap k (XRatFunc k n)) := by
  have : CharZero (XRatFunc k n) := charZero_xRatFunc k n
  have hsmap_ne : s.map (algebraMap k (XRatFunc k n)) ≠ 0 := by
    intro h0
    apply hs
    ext m
    have hc := congrArg (fun f : Polynomial (XRatFunc k n) ↦ f.coeff m) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact (algebraMap k (XRatFunc k n)).injective (hc.trans (map_zero _).symm)
  have hdeg_pos : 1 ≤ r.natDegree := by
    by_contra hlt
    exact hrirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hrmon (by omega) ▸ isUnit_one)
  have hex_mult : ∀ d : ℕ, ∀ f : Polynomial (XRatFunc k n),
      f ≠ 0 → f.natDegree ≤ d → r ∣ f →
      ∃ (m : ℕ) (b : Polynomial (XRatFunc k n)), 1 ≤ m ∧ ¬ (r ∣ b) ∧ f = r ^ m * b := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hf hfd hdvd'
      obtain ⟨g, rfl⟩ := hdvd'
      have hg_ne : g ≠ 0 := fun h0 ↦ hf (by rw [h0, mul_zero])
      by_cases hrg : r ∣ g
      · have hg_lt : g.natDegree < d := by
          rw [Polynomial.natDegree_mul hrmon.ne_zero hg_ne] at hfd; omega
        obtain ⟨m, b, hm, hrb, rfl⟩ := ih g.natDegree hg_lt g hg_ne le_rfl hrg
        exact ⟨m + 1, b, by omega, hrb, by rw [pow_succ', mul_assoc]⟩
      · exact ⟨1, g, le_rfl, hrg, by rw [pow_one]⟩
  obtain ⟨m, b, hm, hrb, hseq⟩ := hex_mult _ _ hsmap_ne le_rfl hdvd
  have hderiv_zero : ∀ i : Fin n, polyDerivX k n i r = 0 := by
    intro i
    have h0 := congrArg (polyDerivX k n i) hseq
    rw [polyDerivX_map_algebraMap, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul] at h0
    have hmul : r ^ (m - 1) * (((m : ℕ) : Polynomial (XRatFunc k n)) * (polyDerivX k n i r) * b +
        r * (polyDerivX k n i b)) = 0 := by
      have hm1 : r ^ m = r ^ (m - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      calc r ^ (m - 1) * (((m : ℕ) : Polynomial (XRatFunc k n)) * (polyDerivX k n i r) * b +
            r * (polyDerivX k n i b))
          = r ^ m * polyDerivX k n i b +
              b * (↑m * (r ^ (m - 1) * polyDerivX k n i r)) := by rw [hm1]; ring
        _ = 0 := h0.symm
    have hcancel : ((m : ℕ) : Polynomial (XRatFunc k n)) * (polyDerivX k n i r) * b +
        r * (polyDerivX k n i b) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero (m - 1) hrmon.ne_zero)
    have hrdvd_m : r ∣ ((m : ℕ) : Polynomial (XRatFunc k n)) * (polyDerivX k n i r) * b :=
      ⟨-(polyDerivX k n i b), by linear_combination hcancel⟩
    have hm_ne : ((m : ℕ) : XRatFunc k n) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrdvd_pb : r ∣ polyDerivX k n i r * b := by
      obtain ⟨t, ht⟩ := hrdvd_m
      refine ⟨Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * t, ?_⟩
      have hC : ((m : ℕ) : Polynomial (XRatFunc k n)) = Polynomial.C ((m : ℕ) : XRatFunc k n) := by
        simp
      rw [hC] at ht
      have h1 := congrArg (Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * ·) ht
      calc polyDerivX k n i r * b
          = (Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * Polynomial.C ((m : ℕ) : XRatFunc k n)) *
              (polyDerivX k n i r * b) := by
            rw [← Polynomial.C_mul, inv_mul_cancel₀ hm_ne, map_one, one_mul]
        _ = Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ *
              (Polynomial.C ((m : ℕ) : XRatFunc k n) * polyDerivX k n i r * b) := by ring
        _ = Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * (r * t) := h1
        _ = r * (Polynomial.C ((m : ℕ) : XRatFunc k n)⁻¹ * t) := by ring
    have hrdvd_p : r ∣ polyDerivX k n i r := (hrirr.prime.dvd_or_dvd hrdvd_pb).resolve_right hrb
    by_contra hpne
    have hle : r.natDegree ≤ (polyDerivX k n i r).natDegree :=
      Polynomial.natDegree_le_of_dvd hrdvd_p hpne
    have hlt : (polyDerivX k n i r).natDegree < r.natDegree := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hpne, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [polyDerivX_coeff]
      by_cases hjeq : j = r.natDegree
      · subst hjeq; rw [hrmon.coeff_natDegree, Derivation.map_one_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    omega
  have hcoeff_k : ∀ j : ℕ, ∃ c : k, r.coeff j = algebraMap k (XRatFunc k n) c := fun j ↦
    xRatFunc_eq_algebraMap_of_derivX_eq_zero k n (r.coeff j) fun i ↦ by
      have hc := congrArg (fun f : Polynomial (XRatFunc k n) ↦ f.coeff j) (hderiv_zero i)
      rwa [polyDerivX_coeff, Polynomial.coeff_zero] at hc
  choose c hc using hcoeff_k
  refine ⟨∑ j ∈ r.support, Polynomial.monomial j (c j), ?_⟩
  ext j
  rw [Polynomial.coeff_map, sum_monomial_coeff]
  split_ifs with hj
  · exact hc j
  · rw [map_zero, Polynomial.notMem_support_iff.mp hj]

/-- No nonzero operator in `k(t)⟨∂_t⟩` can annihilate a rational function `p / q ∈ k(x)(t)`
having a non-split monic irreducible pole `r ∣ q` (`r ∉ k[t]`, `r ∤ p`). -/
theorem not_ann_diffOpT_of_non_split_pole
    {p q r : Polynomial (XRatFunc k n)} (hrmon : r.Monic) (hrirr : Irreducible r)
    (hrq : r ∣ q) (hrp : ¬ r ∣ p) (hqne : q ≠ 0)
    (hr_not_k : ¬ ∃ r₀ : Polynomial k, r = r₀.map (algebraMap k (XRatFunc k n)))
    {L : DiffOpT k} (hL : L ≠ 0) :
    diffOpKApply k n (ParamRatFunc k n) (embedOpT k n L)
      (xPolyToParam k n p / xPolyToParam k n q) ≠ 0 := by
  classical
  have : CharZero (XRatFunc k n) := charZero_xRatFunc k n
  have hdeg_pos : 1 ≤ r.natDegree := by
    by_contra hlt
    exact hrirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hrmon (by omega) ▸ isUnit_one)
  have hex_mult : ∀ d : ℕ, ∀ f : Polynomial (XRatFunc k n),
      f ≠ 0 → f.natDegree ≤ d → r ∣ f →
      ∃ (m : ℕ) (u : Polynomial (XRatFunc k n)), 1 ≤ m ∧ ¬ r ∣ u ∧ f = r ^ m * u := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hf hfd hdvd'
      obtain ⟨g, rfl⟩ := hdvd'
      have hg_ne : g ≠ 0 := fun h0 ↦ hf (by rw [h0, mul_zero])
      by_cases hrg : r ∣ g
      · have hg_lt : g.natDegree < d := by
          rw [Polynomial.natDegree_mul hrmon.ne_zero hg_ne] at hfd; omega
        obtain ⟨m, u, hm, hru, rfl⟩ := ih g.natDegree hg_lt g hg_ne le_rfl hrg
        exact ⟨m + 1, u, by omega, hru, by rw [pow_succ', mul_assoc]⟩
      · exact ⟨1, g, le_rfl, hrg, by rw [pow_one]⟩
  obtain ⟨m, u, hm, hru, hqeq⟩ := hex_mult q.natDegree q hqne le_rfl hrq
  have hu_ne : u ≠ 0 := fun h0 ↦ hqne (by rw [hqeq, h0, mul_zero])
  have hr'_not_dvd : ¬ r ∣ r.derivative := by
    intro hdvd'
    have hr'_ne : r.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial (XRatFunc k n) ↦ f.coeff (r.natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hdeg_pos,
        hrmon.coeff_natDegree, one_mul] at hc
      have hcast : ((r.natDegree - 1 : ℕ) : XRatFunc k n) + 1 =
          ((r.natDegree : ℕ) : XRatFunc k n) := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hdeg_pos]
      rw [hcast, Nat.cast_eq_zero] at hc
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd' hr'_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : r.natDegree ≠ 0)
    omega
  have hiter : ∀ j : ℕ, ∃ Pj : Polynomial (XRatFunc k n),
      (derivT k n : ParamRatFunc k n → ParamRatFunc k n)^[j]
        (xPolyToParam k n p / xPolyToParam k n q) =
        xPolyToParam k n Pj / xPolyToParam k n (r ^ (m + j) * u ^ (j + 1)) ∧ ¬ r ∣ Pj := by
    intro j
    induction j with
    | zero => refine ⟨p, by simp [hqeq], hrp⟩
    | succ j ih =>
      obtain ⟨Pj, hPj_eq, hPj_ndvd⟩ := ih
      let Pnext : Polynomial (XRatFunc k n) :=
        r * (Pj.derivative * u - ((j + 1 : ℕ) : Polynomial (XRatFunc k n)) * Pj * u.derivative) -
          ((m + j : ℕ) : Polynomial (XRatFunc k n)) * Pj * r.derivative * u
      have hPnext_ndvd : ¬ r ∣ Pnext := by
        intro hdvd'
        have hdvd1 : r ∣ ((m + j : ℕ) : Polynomial (XRatFunc k n)) * Pj * r.derivative * u := by
          obtain ⟨t, ht⟩ := hdvd'
          refine ⟨(Pj.derivative * u -
            ((j + 1 : ℕ) : Polynomial (XRatFunc k n)) * Pj * u.derivative) - t, ?_⟩
          dsimp only [Pnext] at ht
          linear_combination -ht
        have hmj_ne : ((m + j : ℕ) : XRatFunc k n) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdvd2 : r ∣ Pj * r.derivative * u := by
          obtain ⟨t, ht⟩ := hdvd1
          refine ⟨Polynomial.C ((m + j : ℕ) : XRatFunc k n)⁻¹ * t, ?_⟩
          have hC : ((m + j : ℕ) : Polynomial (XRatFunc k n)) =
              Polynomial.C ((m + j : ℕ) : XRatFunc k n) := by simp
          rw [hC] at ht
          have h1 := congrArg (Polynomial.C ((m + j : ℕ) : XRatFunc k n)⁻¹ * ·) ht
          calc Pj * r.derivative * u
              = (Polynomial.C ((m + j : ℕ) : XRatFunc k n)⁻¹ *
                  Polynomial.C ((m + j : ℕ) : XRatFunc k n)) * (Pj * r.derivative * u) := by
                rw [← Polynomial.C_mul, inv_mul_cancel₀ hmj_ne, map_one, one_mul]
            _ = Polynomial.C ((m + j : ℕ) : XRatFunc k n)⁻¹ *
                  (Polynomial.C ((m + j : ℕ) : XRatFunc k n) * Pj * r.derivative * u) := by ring
            _ = Polynomial.C ((m + j : ℕ) : XRatFunc k n)⁻¹ * (r * t) := h1
            _ = r * (Polynomial.C ((m + j : ℕ) : XRatFunc k n)⁻¹ * t) := by ring
        rcases hrirr.prime.dvd_or_dvd hdvd2 with h1 | hru'
        · rcases hrirr.prime.dvd_or_dvd h1 with h2 | h3
          · exact hPj_ndvd h2
          · exact hr'_not_dvd h3
        · exact hru hru'
      refine ⟨Pnext, ?_, hPnext_ndvd⟩
      rw [Function.iterate_succ_apply', hPj_eq, derivation_div, derivT_xPolyToParam,
        derivT_xPolyToParam]
      have hrx_ne : xPolyToParam k n r ≠ 0 := fun h0 ↦
        hrmon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
      have hux_ne : xPolyToParam k n u ≠ 0 := fun h0 ↦
        hu_ne (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
      have hd_deriv : (r ^ (m + j) * u ^ (j + 1)).derivative =
          r ^ (m + j - 1) * u ^ j *
            (((m + j : ℕ) : Polynomial (XRatFunc k n)) * r.derivative * u +
              ((j + 1 : ℕ) : Polynomial (XRatFunc k n)) * r * u.derivative) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
        have hrm : r ^ (m + j) = r ^ (m + j - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m + j), pow_succ]
        have huj : u ^ (j + 1) = u ^ j * u := pow_succ u j
        rw [hrm, huj]
        simp only [map_natCast, Nat.add_sub_cancel]
        ring
      have hnum_eq : r ^ (m + j) * u ^ (j + 1) * Pj.derivative -
          Pj * (r ^ (m + j) * u ^ (j + 1)).derivative =
          r ^ (m + j - 1) * u ^ j * Pnext := by
        rw [hd_deriv]
        have hrm : r ^ (m + j) = r ^ (m + j - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m + j), pow_succ]
        have huj : u ^ (j + 1) = u ^ j * u := pow_succ u j
        dsimp only [Pnext]
        rw [hrm, huj]
        ring
      have hden_eq : (r ^ (m + j) * u ^ (j + 1)) ^ 2 =
          r ^ (m + j - 1) * u ^ j * (r ^ (m + (j + 1)) * u ^ (j + 1 + 1)) := by
        have h1 : m + j - 1 + (m + (j + 1)) = 2 * (m + j) := by omega
        have h2 : j + (j + 1 + 1) = 2 * (j + 1) := by omega
        calc (r ^ (m + j) * u ^ (j + 1)) ^ 2
            = r ^ (2 * (m + j)) * u ^ (2 * (j + 1)) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
          _ = r ^ (m + j - 1 + (m + (j + 1))) * u ^ (j + (j + 1 + 1)) := by rw [h1, h2]
          _ = r ^ (m + j - 1) * u ^ j * (r ^ (m + (j + 1)) * u ^ (j + 1 + 1)) := by
            rw [pow_add, pow_add]; ring
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hnum_eq, hden_eq,
        map_mul (xPolyToParam k n) (r ^ (m + j - 1) * u ^ j),
        map_mul (xPolyToParam k n) (r ^ (m + j - 1) * u ^ j)]
      have hfac_ne : xPolyToParam k n (r ^ (m + j - 1) * u ^ j) ≠ 0 := by
        rw [map_mul, map_pow, map_pow]
        exact mul_ne_zero (pow_ne_zero _ hrx_ne) (pow_ne_zero _ hux_ne)
      exact mul_div_mul_left _ _ hfac_ne
  choose Pj hPj_eq hPj_ndvd using hiter
  have hfracL : ∀ j : ℕ, ∃ a b : Polynomial k, b ≠ 0 ∧
      L.coeff j = algebraMap (Polynomial k) (RatFunc k) a /
        algebraMap (Polynomial k) (RatFunc k) b := by
    intro j
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective (A := Polynomial k) (L.coeff j)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, heq.symm⟩
  choose aL bL hbL_ne hfracL_eq using hfracL
  let s : Polynomial k := ∏ j ∈ L.toFinsupp.support, bL j
  have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hbL_ne j
  let cL : ℕ → Polynomial k := fun j ↦
    if hj : j ∈ L.toFinsupp.support then aL j * ∏ l ∈ L.toFinsupp.support.erase j, bL l else 0
  let L' : DiffOpT k := OreExtension.C (algebraMap (Polynomial k) (RatFunc k) s) * L
  have hs_rat_ne : algebraMap (Polynomial k) (RatFunc k) s ≠ 0 := fun h0 ↦
    hs_ne (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k)
      (h0.trans (map_zero _).symm))
  have hL'_ne : L' ≠ 0 := by
    have hCne : (OreExtension.C (algebraMap (Polynomial k) (RatFunc k) s) : DiffOpT k) ≠ 0 := by
      intro h0
      have hc := congrArg (fun T : DiffOpT k ↦ T.coeff 0) h0
      simp only [OreExtension.coeff_C, ↓reduceIte, OreExtension.coeff_zero] at hc
      exact hs_rat_ne hc
    exact uniDiffOp_mul_ne_zero k (RatFunc k) hCne hL
  have hL'_coeff : ∀ j : ℕ, L'.coeff j = algebraMap (Polynomial k) (RatFunc k) (cL j) := by
    intro j
    dsimp only [L', cL]
    rw [OreExtension.coeff_C_mul]
    split_ifs with hj
    · rw [hfracL_eq j]
      have hprod : s = bL j * ∏ l ∈ L.toFinsupp.support.erase j, bL l :=
        (Finset.mul_prod_erase L.toFinsupp.support bL hj).symm
      have hb_ne : algebraMap (Polynomial k) (RatFunc k) (bL j) ≠ 0 := fun h0 ↦
        hbL_ne j (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k)
          (h0.trans (map_zero _).symm))
      rw [hprod, map_mul, map_mul]
      field_simp [hb_ne]
    · have h0 : L.coeff j = 0 := by
        rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hj
      rw [h0, mul_zero, map_zero]
  intro hLz
  have hL'z : diffOpKApply k n (ParamRatFunc k n) (embedOpT k n L')
      (xPolyToParam k n p / xPolyToParam k n q) = 0 := by
    dsimp only [L']
    rw [map_mul, diffOpKApply_mul, hLz, diffOpKApply_zero_right]
  rw [diffOpKApply_apply_eq_sum, embedOpT_opDeg] at hL'z
  let d := opDeg k (RatFunc k) L'
  have hcd_ne : cL d ≠ 0 := by
    intro h0
    have hlc : L'.coeff d ≠ 0 := by
      rw [← opLC_eq]; exact (opLC_eq_zero_iff k _).not.mpr hL'_ne
    apply hlc
    rw [hL'_coeff d, h0, map_zero]
  have hderiv_self : (extDerivT k n (ParamRatFunc k n) : ParamRatFunc k n → ParamRatFunc k n) =
      derivT k n := by
    ext f
    have h1 := extDerivT_algebraMap k n (ParamRatFunc k n) f
    simpa using h1
  have hsum_poly : ∑ j ∈ Finset.range (d + 1),
      (cL j).map (algebraMap k (XRatFunc k n)) * Pj j * r ^ (d - j) * u ^ (d - j) = 0 := by
    apply xPolyToParam_injective k n
    rw [map_zero, map_sum]
    have hmul0 : xPolyToParam k n (r ^ (m + d) * u ^ (d + 1)) *
        (∑ j ∈ Finset.range (d + 1),
          (algebraMap (ParamRatFunc k n) (ParamRatFunc k n)) ((embedOpT k n L').coeff j) *
            (extDerivT k n (ParamRatFunc k n) : ParamRatFunc k n → ParamRatFunc k n)^[j]
              (xPolyToParam k n p / xPolyToParam k n q)) = 0 := by
      rw [hL'z, mul_zero]
    rw [Finset.mul_sum] at hmul0
    rw [← hmul0]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hderiv_self, hPj_eq j, embedOpT_coeff, hL'_coeff j, Algebra.algebraMap_self,
      RingHom.id_apply, ← xPolyToParam_map_algebraMap]
    have hrx_ne : xPolyToParam k n r ≠ 0 := fun h0 ↦
      hrmon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
    have hux_ne : xPolyToParam k n u ≠ 0 := fun h0 ↦
      hu_ne (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
    have hden_ne : xPolyToParam k n (r ^ (m + j) * u ^ (j + 1)) ≠ 0 := by
      rw [map_mul, map_pow, map_pow]
      exact mul_ne_zero (pow_ne_zero _ hrx_ne) (pow_ne_zero _ hux_ne)
    have hfac : r ^ (m + d) * u ^ (d + 1) =
        (r ^ (m + j) * u ^ (j + 1)) * (r ^ (d - j) * u ^ (d - j)) := by
      have h1 : m + j + (d - j) = m + d := by omega
      have h2 : j + 1 + (d - j) = d + 1 := by omega
      calc r ^ (m + d) * u ^ (d + 1)
          = r ^ (m + j + (d - j)) * u ^ (j + 1 + (d - j)) := by rw [h1, h2]
        _ = (r ^ (m + j) * u ^ (j + 1)) * (r ^ (d - j) * u ^ (d - j)) := by
          rw [pow_add, pow_add]; ring
    rw [hfac]
    simp only [map_mul]
    field_simp [hden_ne]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one] at hsum_poly
  have hrdvd_sum : r ∣ ∑ j ∈ Finset.range d,
      (cL j).map (algebraMap k (XRatFunc k n)) * Pj j * r ^ (d - j) * u ^ (d - j) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hjlt : j < d := Finset.mem_range.mp hj
    have hdvd_pow : r ∣ r ^ (d - j) := dvd_pow_self r (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_pow _) _
  have hrdvd_top : r ∣ (cL d).map (algebraMap k (XRatFunc k n)) * Pj d := by
    obtain ⟨t, ht⟩ := hrdvd_sum
    exact ⟨-t, by linear_combination hsum_poly - ht⟩
  have hrdvd_cd : r ∣ (cL d).map (algebraMap k (XRatFunc k n)) :=
    (hrirr.prime.dvd_or_dvd hrdvd_top).resolve_right (hPj_ndvd d)
  exact hr_not_k (monic_irreducible_mem_polyK_of_dvd_map k n hrmon hrirr hcd_ne hrdvd_cd)

/-- **Semisplit rational function characterization** (`main.tex:687`):
For any reduced rational function `p / q ∈ k(x₁, …, xₙ)(t)` (`q` monic, `IsCoprime p q`),
`p / q` is semisplit in any differential extension `U` if and only if `q ∈ k[t]`. -/
theorem isSemisplit_paramRatFunc_iff
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {p q : Polynomial (XRatFunc k n)} (hq_mon : q.Monic) (hcop : IsCoprime p q) :
    IsSemisplit k n U
        (algebraMap (ParamRatFunc k n) U (xPolyToParam k n p / xPolyToParam k n q)) ↔
      ∃ q₀ : Polynomial k, q = q₀.map (algebraMap k (XRatFunc k n)) := by
  constructor
  · intro hsemi
    by_cases hp0 : p = 0
    · subst hp0
      have hu : IsUnit q := by
        obtain ⟨u, v, huv⟩ := hcop
        rw [mul_zero, zero_add] at huv
        exact isUnit_iff_exists_inv.mpr ⟨v, mul_comm v q ▸ huv⟩
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon
        (Polynomial.natDegree_eq_zero_of_isUnit hu)
      exact ⟨1, by rw [hq1, Polynomial.map_one]⟩
    · let f : ParamRatFunc k n := xPolyToParam k n p / xPolyToParam k n q
      have hqx_ne : xPolyToParam k n q ≠ 0 := fun h0 ↦
        hq_mon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
      have hpx_ne : xPolyToParam k n p ≠ 0 := fun h0 ↦
        hp0 (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
      have hf_ne : f ≠ 0 := div_ne_zero hpx_ne hqx_ne
      let P : DiffOpK k n := OreExtension.C f * OreExtension.X - OreExtension.C (derivT k n f)
      have hPne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun T : DiffOpK k n ↦ T.coeff 1) h0
        dsimp only [P] at hc
        rw [OreExtension.coeff_sub, OreExtension.coeff_C_mul, OreExtension.coeff_X,
          OreExtension.coeff_C, OreExtension.coeff_zero] at hc
        simp only [↓reduceIte, mul_one, one_ne_zero, sub_zero] at hc
        exact hf_ne hc
      have hPf : diffOpKApply k n U P (algebraMap (ParamRatFunc k n) U f) = 0 := by
        dsimp only [P]
        rw [sub_eq_add_neg, diffOpKApply_add_left, diffOpKApply_mul, diffOpKApply_C,
          diffOpKApply_X, show -(OreExtension.C (derivT k n f) : DiffOpK k n) =
            OreExtension.C (-(derivT k n f)) by rw [map_neg],
          diffOpKApply_C, extDerivT_algebraMap, map_neg, neg_mul]
        ring
      obtain ⟨L, hLne, hLz⟩ := exists_ann_diffOpT_of_isSemisplit k n U hPne hPf hsemi
      have hLz_K : diffOpKApply k n (ParamRatFunc k n) (embedOpT k n L) f = 0 := by
        apply (algebraMap (ParamRatFunc k n) U).injective
        rw [map_zero, ← hLz, diffOpKApply_apply_eq_sum, diffOpKApply_apply_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        have hiter_alg : ∀ (r : ℕ) (x : ParamRatFunc k n),
            algebraMap (ParamRatFunc k n) U ((extDerivT k n (ParamRatFunc k n) :
              ParamRatFunc k n → ParamRatFunc k n)^[r] x) =
            (extDerivT k n U : U → U)^[r] (algebraMap (ParamRatFunc k n) U x) := by
          intro r
          induction r with
          | zero => intro _; rfl
          | succ r ihr =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihr,
              extDerivT_algebraMap]
            congr 1
            have h1 := extDerivT_algebraMap k n (ParamRatFunc k n)
              ((extDerivT k n (ParamRatFunc k n) : ParamRatFunc k n → ParamRatFunc k n)^[r] x)
            simpa using h1
        exact hiter_alg j f
      suffices hfact : ∀ d : ℕ, ∀ g : Polynomial (XRatFunc k n),
          g.Monic → g.natDegree ≤ d →
          (∀ r : Polynomial (XRatFunc k n), r.Monic → Irreducible r → r ∣ g →
            ∃ r₀ : Polynomial k, r = r₀.map (algebraMap k (XRatFunc k n))) →
          ∃ g₀ : Polynomial k, g = g₀.map (algebraMap k (XRatFunc k n)) by
        refine hfact q.natDegree q hq_mon le_rfl fun r hrmon hrirr hrq ↦ ?_
        by_contra hr_not_k
        have hrp : ¬ r ∣ p := fun hrp' ↦
          hrirr.not_isUnit (isUnit_of_dvd_one (hcop.isUnit_of_dvd' hrp' hrq).dvd)
        exact not_ann_diffOpT_of_non_split_pole k n hrmon hrirr hrq hrp hq_mon.ne_zero
          hr_not_k hLne hLz_K
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro g hgmon hgd hall
        by_cases hdeg0 : g.natDegree = 0
        · exact ⟨1, by rw [Polynomial.eq_one_of_monic_natDegree_zero hgmon hdeg0,
            Polynomial.map_one]⟩
        · have hnotu : ¬ IsUnit g := fun hu ↦ hdeg0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
          obtain ⟨r₀, hr₀irr, hr₀g⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hgmon.ne_zero
          let r := Polynomial.C r₀.leadingCoeff⁻¹ * r₀
          have hrmon : r.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
            exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr₀irr.ne_zero)
          have hr_assoc : Associated r₀ r :=
            ⟨(Units.mk0 r₀.leadingCoeff⁻¹
              (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr₀irr.ne_zero))).map
              Polynomial.C.toMonoidHom, by simp [r, mul_comm]⟩
          have hrirr : Irreducible r := hr_assoc.irreducible hr₀irr
          have hrg : r ∣ g := hr_assoc.dvd_iff_dvd_left.mp hr₀g
          obtain ⟨rK, hrK⟩ := hall r hrmon hrirr hrg
          obtain ⟨g', hg'⟩ := hrg
          have hg'_mon : g'.Monic := by
            have hlc := congrArg Polynomial.leadingCoeff hg'
            rw [hgmon.leadingCoeff, Polynomial.leadingCoeff_mul, hrmon.leadingCoeff, one_mul] at hlc
            exact hlc.symm
          have hr_deg_pos : 1 ≤ r.natDegree := by
            by_contra hlt
            exact hrirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hrmon (by omega) ▸
              isUnit_one)
          have hg'_lt : g'.natDegree < d := by
            have hdeg := congrArg Polynomial.natDegree hg'
            rw [Polynomial.natDegree_mul hrmon.ne_zero hg'_mon.ne_zero] at hdeg
            omega
          obtain ⟨g'K, hg'K⟩ := ih g'.natDegree hg'_lt g' hg'_mon le_rfl
            fun s hsmon hsirr hsg' ↦ hall s hsmon hsirr (dvd_trans hsg' ⟨r, by rw [hg', mul_comm]⟩)
          exact ⟨rK * g'K, by rw [Polynomial.map_mul, ← hrK, ← hg'K, ← hg']⟩
  · rintro ⟨q₀, rfl⟩
    rw [xPolyToParam_map_algebraMap, map_div₀, div_eq_mul_inv, ← mem_semisplitSubring_iff]
    refine (semisplitSubring k n U).mul_mem ?_ ?_
    · rw [p.as_sum_range, map_sum, map_sum]
      refine (semisplitSubring k n U).sum_mem fun i _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, xPolyToParam_C, xPolyToParam_X,
        map_mul, map_pow]
      refine (semisplitSubring k n U).mul_mem ?_ ?_
      · rw [mem_semisplitSubring_iff]
        exact isSemisplit_of_mem_constT k n U (xRatFuncToParam_mem_constT k n U (p.coeff i))
      · refine (semisplitSubring k n U).pow_mem ?_ i
        rw [mem_semisplitSubring_iff]
        have htX : algebraMap (ParamRatFunc k n) U (varT k n) ∈ constX k n U := by
          rw [← ratFuncToParam_algebraMap_X]
          exact ratFuncToParam_mem_constX k n U _
        exact isSemisplit_of_mem_constX k n U htX
    · rw [mem_semisplitSubring_iff]
      exact isSemisplit_of_mem_constX k n U
        ((constX k n U).inv_mem (ratFuncToParam_mem_constX k n U _))

/-- Every semisplit rational function `f ∈ K` decomposes as a finite sum `∑ h_j * β_j` with
`h_j ∈ k(x₁, …, xₙ)` and `β_j ∈ k(t) \ {0}` (`main.tex:712`, Algorithm `ALG:completelyreducible`
Step 6). -/
theorem isSemisplit_paramRatFunc_split_decomp
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {f : ParamRatFunc k n}
    (hf : IsSemisplit k n U (algebraMap (ParamRatFunc k n) U f)) :
    ∃ (s : ℕ) (h : Fin s → XRatFunc k n) (β : Fin s → RatFunc k),
      (∀ j, β j ≠ 0) ∧
      f = ∑ j, xRatFuncToParam k n (h j) * ratFuncToParam k n (β j) := by
  obtain ⟨p, q, hq_mon, hcop, rfl⟩ := exists_coprime_monic_xPoly_div k n f
  obtain ⟨q₀, rfl⟩ := (isSemisplit_paramRatFunc_iff k n U hq_mon hcop).mp hf
  have hq₀_ne : q₀ ≠ 0 := by intro h0; subst h0; simp at hq_mon
  let d := p.natDegree + 1
  refine ⟨d, fun i ↦ p.coeff i.val,
    fun i ↦ algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ i.val) /
      algebraMap (Polynomial k) (RatFunc k) q₀,
    fun i ↦ div_ne_zero
      (fun h0 ↦ pow_ne_zero i.val Polynomial.X_ne_zero
        (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (h0.trans (map_zero _).symm)))
      (fun h0 ↦ hq₀_ne (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k)
        (h0.trans (map_zero _).symm))), ?_⟩
  rw [xPolyToParam_map_algebraMap]
  conv_lhs => rw [p.as_sum_range]
  rw [map_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, xPolyToParam_C, xPolyToParam_X,
    map_div₀, map_pow, map_pow, ratFuncToParam_algebraMap_X, mul_div_assoc]

/-- Remainder characterization of semisplit `k(x)`-linear combinations (`main.tex:687`):
if `q = q₁ * q₂` with `q₁, q₂ ∈ k(x)[t]` monic, `q₂ ∈ k[t]`, and no monic irreducible factor of
`q₁` lies in `k[t]`, then a `k(x)`-linear combination `∑ c_i (v_i / q)` is semisplit if and only
if `∑ c_i (v_i %ₘ q₁) = 0`. -/
theorem isSemisplit_linearCombination_iff_rem_zero
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {q₁ q₂ : Polynomial (XRatFunc k n)} (hq₁_mon : q₁.Monic) (hq₂_mon : q₂.Monic)
    (hq₂_k : ∃ q₂₀ : Polynomial k, q₂ = q₂₀.map (algebraMap k (XRatFunc k n)))
    (hq₁_nonsplit : ∀ r : Polynomial (XRatFunc k n), r.Monic → Irreducible r → r ∣ q₁ →
      ¬ ∃ r₀ : Polynomial k, r = r₀.map (algebraMap k (XRatFunc k n)))
    {ℓ : ℕ} (v : Fin ℓ → Polynomial (XRatFunc k n)) (c : Fin ℓ → XRatFunc k n) :
    IsSemisplit k n U (algebraMap (ParamRatFunc k n) U
        (∑ i : Fin ℓ, xRatFuncToParam k n (c i) *
          (xPolyToParam k n (v i) / xPolyToParam k n (q₁ * q₂)))) ↔
      ∑ i : Fin ℓ, Polynomial.C (c i) * (v i %ₘ q₁) = 0 := by
  classical
  let P : Polynomial (XRatFunc k n) := ∑ i : Fin ℓ, Polynomial.C (c i) * v i
  have hsum_eq : (∑ i : Fin ℓ, xRatFuncToParam k n (c i) *
        (xPolyToParam k n (v i) / xPolyToParam k n (q₁ * q₂))) =
      xPolyToParam k n P / xPolyToParam k n (q₁ * q₂) := by
    dsimp only [P]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul (xPolyToParam k n) (Polynomial.C (c i)), xPolyToParam_C, mul_div_assoc]
  rw [hsum_eq]
  have hC_mod : ∀ (a : XRatFunc k n) (f : Polynomial (XRatFunc k n)),
      (Polynomial.C a * f) %ₘ q₁ = Polynomial.C a * (f %ₘ q₁) := by
    intro a f
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hq1 : q₁ = 1
      · subst hq1; simp
      · have hdeg : (Polynomial.C a * (f %ₘ q₁)).degree < q₁.degree := by
          rw [Polynomial.degree_C_mul ha]
          exact Polynomial.degree_modByMonic_lt f hq₁_mon
        have hdiv : q₁ ∣ Polynomial.C a * f - Polynomial.C a * (f %ₘ q₁) := by
          refine ⟨Polynomial.C a * (f /ₘ q₁), ?_⟩
          have h := Polynomial.modByMonic_add_div f q₁
          linear_combination -Polynomial.C a * h
        rw [Polynomial.modByMonic_eq_of_dvd_sub hq₁_mon hdiv,
          (Polynomial.modByMonic_eq_self_iff hq₁_mon).mpr hdeg]
  have hrem_eq : P %ₘ q₁ = ∑ i : Fin ℓ, Polynomial.C (c i) * (v i %ₘ q₁) := by
    dsimp only [P]
    have hsum_mod : ∀ (s : Finset (Fin ℓ)) (f : Fin ℓ → Polynomial (XRatFunc k n)),
        (∑ i ∈ s, f i) %ₘ q₁ = ∑ i ∈ s, f i %ₘ q₁ := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
    rw [hsum_mod]
    refine Finset.sum_congr rfl fun i _ ↦ hC_mod (c i) (v i)
  rw [← hrem_eq, Polynomial.modByMonic_eq_zero_iff_dvd hq₁_mon]
  constructor
  · intro hsemi
    obtain ⟨p', q', hq'_mon, hcop', heq⟩ :=
      exists_coprime_monic_xPoly_div k n (xPolyToParam k n P / xPolyToParam k n (q₁ * q₂))
    rw [heq] at hsemi
    obtain ⟨q₀, rfl⟩ := (isSemisplit_paramRatFunc_iff k n U hq'_mon hcop').mp hsemi
    have hcross : P * q₀.map (algebraMap k (XRatFunc k n)) = p' * (q₁ * q₂) := by
      apply xPolyToParam_injective k n
      rw [map_mul, map_mul]
      have hq12_ne : xPolyToParam k n (q₁ * q₂) ≠ 0 := fun h0 ↦
        (hq₁_mon.mul hq₂_mon).ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
      have hq0_ne : xPolyToParam k n (q₀.map (algebraMap k (XRatFunc k n))) ≠ 0 := fun h0 ↦
        hq'_mon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
      exact (div_eq_div_iff hq12_ne hq0_ne).mp heq
    have hq₀_ne : q₀ ≠ 0 := by intro h0; subst h0; simp at hq'_mon
    have hcop_q1_q0 : IsCoprime q₁ (q₀.map (algebraMap k (XRatFunc k n))) := by
      let g := EuclideanDomain.gcd q₁ (q₀.map (algebraMap k (XRatFunc k n)))
      have hg_ne : g ≠ 0 := fun h0 ↦
        hq₁_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hg_u : IsUnit g := by
        by_contra hnotu
        obtain ⟨r₀, hr₀irr, hr₀g⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hg_ne
        let r := Polynomial.C r₀.leadingCoeff⁻¹ * r₀
        have hrmon : r.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr₀irr.ne_zero)
        have hr_assoc : Associated r₀ r :=
          ⟨(Units.mk0 r₀.leadingCoeff⁻¹
            (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr₀irr.ne_zero))).map
            Polynomial.C.toMonoidHom, by simp [r, mul_comm]⟩
        have hrirr : Irreducible r := hr_assoc.irreducible hr₀irr
        have hrg : r ∣ g := hr_assoc.dvd_iff_dvd_left.mp hr₀g
        exact hq₁_nonsplit r hrmon hrirr (dvd_trans hrg (EuclideanDomain.gcd_dvd_left _ _))
          (monic_irreducible_mem_polyK_of_dvd_map k n hrmon hrirr hq₀_ne
            (dvd_trans hrg (EuclideanDomain.gcd_dvd_right _ _)))
      obtain ⟨u, hu⟩ := hg_u
      let uinv : Polynomial (XRatFunc k n) := ↑u⁻¹
      refine ⟨uinv *
        EuclideanDomain.gcdA q₁ (q₀.map (algebraMap k (XRatFunc k n))),
        uinv *
        EuclideanDomain.gcdB q₁ (q₀.map (algebraMap k (XRatFunc k n))), ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab q₁ (q₀.map (algebraMap k (XRatFunc k n)))
      calc uinv *
              EuclideanDomain.gcdA q₁ (q₀.map (algebraMap k (XRatFunc k n))) * q₁ +
            uinv *
              EuclideanDomain.gcdB q₁ (q₀.map (algebraMap k (XRatFunc k n))) *
              q₀.map (algebraMap k (XRatFunc k n))
          = uinv *
              (q₁ * EuclideanDomain.gcdA q₁ (q₀.map (algebraMap k (XRatFunc k n))) +
                q₀.map (algebraMap k (XRatFunc k n)) *
                  EuclideanDomain.gcdB q₁ (q₀.map (algebraMap k (XRatFunc k n)))) := by ring
        _ = uinv * g := by rw [← hbez]
        _ = (↑u⁻¹ : Polynomial (XRatFunc k n)) * ↑u := by rw [← hu]
        _ = 1 := Units.inv_mul u
    exact hcop_q1_q0.dvd_of_dvd_mul_right ⟨p' * q₂, by rw [hcross]; ring⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨q₂₀, rfl⟩ := hq₂_k
    have hq1_ne : xPolyToParam k n q₁ ≠ 0 := fun h0 ↦
      hq₁_mon.ne_zero (xPolyToParam_injective k n (h0.trans (map_zero _).symm))
    have hsimp :
        xPolyToParam k n P / xPolyToParam k n (q₁ * q₂₀.map (algebraMap k (XRatFunc k n))) =
        xPolyToParam k n Q / xPolyToParam k n (q₂₀.map (algebraMap k (XRatFunc k n))) := by
      rw [hQ, map_mul, map_mul, mul_div_mul_left _ _ hq1_ne]
    rw [hsimp, xPolyToParam_map_algebraMap, map_div₀, div_eq_mul_inv, ← mem_semisplitSubring_iff]
    refine (semisplitSubring k n U).mul_mem ?_ ?_
    · rw [Q.as_sum_range, map_sum, map_sum]
      refine (semisplitSubring k n U).sum_mem fun i _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, xPolyToParam_C, xPolyToParam_X,
        map_mul, map_pow]
      refine (semisplitSubring k n U).mul_mem ?_ ?_
      · rw [mem_semisplitSubring_iff]
        exact isSemisplit_of_mem_constT k n U (xRatFuncToParam_mem_constT k n U (Q.coeff i))
      · refine (semisplitSubring k n U).pow_mem ?_ i
        rw [mem_semisplitSubring_iff]
        have htX : algebraMap (ParamRatFunc k n) U (varT k n) ∈ constX k n U := by
          rw [← ratFuncToParam_algebraMap_X]
          exact ratFuncToParam_mem_constX k n U _
        exact isSemisplit_of_mem_constX k n U htX
    · rw [mem_semisplitSubring_iff]
      exact isSemisplit_of_mem_constX k n U
        ((constX k n U).inv_mem (ratFuncToParam_mem_constX k n U _))

end SemisplitRatFunc

end Papers.arxiv_2101_06576
