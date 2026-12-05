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

public import Mathlib.RingTheory.Adjoin.Basic
public import Papers.arxiv_2101_06576.DiffField

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evaluation of Rational Functions at `x = c ∈ kⁿ`

This module defines polynomial and rational-function evaluation `x ↦ c ∈ kⁿ` from
`K = k(t, x₁, …, xₙ)` into `k(t)`, the subalgebra `k(t)[x₁, …, xₙ, 1/r]` (`locSubalgebra`),
and the regular subalgebra `evalAtXSubalgebra k n c` together with the evaluation algebra
homomorphism `evalAtXAlgHom k n c` intertwining `∂_t` with `d/dt`.

Corresponds to the specialization notation `P_{x=c}` and localization `k(t)[x, 1/r]` in
Section 4 (`main.tex:552-558, 595-685`) of `main.tex`
(`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open MvPolynomial

section EvalAtX

variable (k : Type*) [Field k] (n : ℕ)

/-- Evaluation of a polynomial in `k[t, x₁, …, xₙ]` at `x = c ∈ kⁿ`, yielding a polynomial in
`k[t]`. -/
def evalPolyAtX (c : Fin n → k) : ParamPoly k n →ₐ[k] Polynomial k :=
  MvPolynomial.aeval fun v ↦ match v with
    | none => Polynomial.X
    | some i => Polynomial.C (c i)

@[simp]
theorem evalPolyAtX_polyT (c : Fin n → k) : evalPolyAtX k n c (polyT k n) = Polynomial.X := by
  rw [polyT_eq]; simp [evalPolyAtX]

@[simp]
theorem evalPolyAtX_polyX (c : Fin n → k) (i : Fin n) :
    evalPolyAtX k n c (polyX k n i) = Polynomial.C (c i) := by
  rw [polyX_eq]; simp [evalPolyAtX]

@[simp]
theorem evalPolyAtX_polyTToParam (c : Fin n → k) (p : Polynomial k) :
    evalPolyAtX k n c (polyTToParam k n p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    rw [polyTToParam_monomial, map_mul, map_pow, evalPolyAtX_polyT]
    simp [evalPolyAtX, Polynomial.C_mul_X_pow_eq_monomial]

/-- `evalPolyAtX c` intertwines `pderiv none` with `Polynomial.derivative`. -/
theorem evalPolyAtX_pderiv_none (c : Fin n → k) (p : ParamPoly k n) :
    evalPolyAtX k n c (MvPolynomial.pderiv none p) =
      Polynomial.derivative (evalPolyAtX k n c p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalPolyAtX]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    cases v with
    | none =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul,
        evalPolyAtX, aeval_X, Polynomial.derivative_mul, Polynomial.derivative_X]
      simp only [evalPolyAtX] at hp
      rw [hp]
    | some i =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i),
        mul_zero, add_zero, map_mul, evalPolyAtX, aeval_X, Polynomial.derivative_mul,
        Polynomial.derivative_C, mul_zero, add_zero]
      simp only [evalPolyAtX] at hp
      rw [hp]

private lemma polynomial_exists_eval_ne_zero [Infinite k] {p : Polynomial k} (hp : p ≠ 0) :
    ∃ a : k, p.eval a ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  refine ⟨a, fun h0 ↦ ha ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h0

/-- Nonzero multivariate polynomials over an infinite field do not vanish identically. -/
theorem mvPoly_exists_eval_ne_zero {m : ℕ} [Infinite k] {p : MvPolynomial (Fin m) k}
    (hp : p ≠ 0) : ∃ c : Fin m → k, MvPolynomial.eval c p ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have h0 : ∀ f : MvPolynomial (Fin 0) k,
        (MvPolynomial.isEmptyAlgEquiv k (Fin 0)) f = MvPolynomial.eval Fin.elim0 f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X _ i _ => exact i.elim0
    intro hev
    apply hp
    apply (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).injective
    rw [h0 p, hev, map_zero]
  | succ m ih =>
    let q : Polynomial (MvPolynomial (Fin m) k) := MvPolynomial.finSuccEquiv k m p
    have hq : q ≠ 0 := by
      intro h0
      exact hp ((MvPolynomial.finSuccEquiv k m).injective (by simpa [q] using h0))
    have hne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    obtain ⟨c', hc'⟩ := ih hne
    let r : Polynomial k := q.map (MvPolynomial.eval c')
    have hr : r ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : Polynomial k ↦ f.coeff q.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
      exact hc' h1
    obtain ⟨a, ha⟩ := polynomial_exists_eval_ne_zero k hr
    refine ⟨Fin.cons a c', ?_⟩
    have heval : MvPolynomial.eval (Fin.cons a c') p = r.eval a := by
      simpa [r, q] using MvPolynomial.eval_eq_eval_mv_eval' c' a p
    rw [heval]
    exact ha

/-- Over an infinite field `k`, every nonzero `r ∈ k[t, x₁, …, xₙ]` has `c ∈ kⁿ` with
`r(c, t) ≠ 0` in `k[t]`. -/
theorem exists_evalPolyAtX_ne_zero [Infinite k] {r : ParamPoly k n} (hr : r ≠ 0) :
    ∃ c : Fin n → k, evalPolyAtX k n c r ≠ 0 := by
  let P : Polynomial (MvPolynomial (Fin n) k) := MvPolynomial.optionEquivLeft k (Fin n) r
  have hP : P ≠ 0 := by
    intro h0
    exact hr ((MvPolynomial.optionEquivLeft k (Fin n)).injective (by simpa [P] using h0))
  have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  obtain ⟨c, hc⟩ := mvPoly_exists_eval_ne_zero k hlc
  refine ⟨c, ?_⟩
  have hmap_all : ∀ f : ParamPoly k n,
      evalPolyAtX k n c f =
        (MvPolynomial.optionEquivLeft k (Fin n) f).map (MvPolynomial.eval c) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp [evalPolyAtX, MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.map_add, hp, hq]
    | mul_X p v hp =>
      cases v with
      | none =>
        rw [map_mul, map_mul, Polynomial.map_mul, hp]
        simp [evalPolyAtX, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X]
      | some i =>
        rw [map_mul, map_mul, Polynomial.map_mul, hp]
        simp [evalPolyAtX, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C]
  have hmap : evalPolyAtX k n c r = P.map (MvPolynomial.eval c) := hmap_all r
  have hcoeff : (evalPolyAtX k n c r).coeff P.natDegree =
      MvPolynomial.eval c (P.coeff P.natDegree) := by
    rw [hmap, Polynomial.coeff_map]
  intro h0
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact hc hcoeff.symm

/-- The subalgebra of `K = k(t, x₁, …, xₙ)` consisting of rational functions regular at `x = c`,
i.e. representable as `p / q` with `q(c, t) ≠ 0`. -/
def evalAtXSubalgebra (c : Fin n → k) : Subalgebra k (ParamRatFunc k n) where
  carrier := { a | ∃ p q : ParamPoly k n, evalPolyAtX k n c q ≠ 0 ∧
    a = algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
      algebraMap (ParamPoly k n) (ParamRatFunc k n) q }
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  algebraMap_mem' r := ⟨MvPolynomial.C r, 1, by simp, by
    simp [IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n)]⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    have hq₁0 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q₁ ≠ 0 := by
      intro h; apply hq₁
      have h0 : q₁ = 0 :=
        FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h)
      simp [h0]
    have hq₂0 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q₂ ≠ 0 := by
      intro h; apply hq₂
      have h0 : q₂ = 0 :=
        FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h)
      simp [h0]
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [mul_ne_zero hq₁ hq₂], ?_⟩
    simp only [map_add, map_mul]
    field_simp [hq₁0, hq₂0]
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, by simp [mul_ne_zero hq₁ hq₂], ?_⟩
    simp only [map_mul]
    ring

theorem mem_evalAtXSubalgebra_iff (c : Fin n → k) (a : ParamRatFunc k n) :
    a ∈ evalAtXSubalgebra k n c ↔
      ∃ p q : ParamPoly k n, evalPolyAtX k n c q ≠ 0 ∧
        a = algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
          algebraMap (ParamPoly k n) (ParamRatFunc k n) q := Iff.rfl

/-- The subalgebra `evalAtXSubalgebra k n c` is closed under `∂_t`. -/
theorem derivT_mem_evalAtXSubalgebra (c : Fin n → k) {a : ParamRatFunc k n}
    (ha : a ∈ evalAtXSubalgebra k n c) :
    derivT k n a ∈ evalAtXSubalgebra k n c := by
  rcases (mem_evalAtXSubalgebra_iff k n c a).mp ha with ⟨p, q, hq, rfl⟩
  rw [mem_evalAtXSubalgebra_iff]
  refine ⟨q * MvPolynomial.pderiv none p - p * MvPolynomial.pderiv none q, q ^ 2,
    by simp [pow_ne_zero 2 hq], ?_⟩
  simp [derivation_div]

/-- Every element of `k(t)` lies in `evalAtXSubalgebra k n c`. -/
theorem ratFuncToParam_mem_evalAtXSubalgebra (c : Fin n → k) (f : RatFunc k) :
    ratFuncToParam k n f ∈ evalAtXSubalgebra k n c := by
  obtain ⟨p, q, hq_mem, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) f
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
  rw [mem_evalAtXSubalgebra_iff]
  refine ⟨polyTToParam k n p, polyTToParam k n q, by simpa using hq0, ?_⟩
  simp

private def evalFrac (c : Fin n → k) (p q : ParamPoly k n) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c p) /
    algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c q)

private lemma evalFrac_eq (c : Fin n → k) {p₁ q₁ p₂ q₂ : ParamPoly k n}
    (hq₁ : evalPolyAtX k n c q₁ ≠ 0) (hq₂ : evalPolyAtX k n c q₂ ≠ 0)
    (heq : algebraMap (ParamPoly k n) (ParamRatFunc k n) p₁ /
        algebraMap (ParamPoly k n) (ParamRatFunc k n) q₁ =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) p₂ /
        algebraMap (ParamPoly k n) (ParamRatFunc k n) q₂) :
    evalFrac k n c p₁ q₁ = evalFrac k n c p₂ q₂ := by
  have hq₁0 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q₁ ≠ 0 := by
    intro h; apply hq₁
    have h0 : q₁ = 0 :=
      FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h)
    simp [h0]
  have hq₂0 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q₂ ≠ 0 := by
    intro h; apply hq₂
    have h0 : q₂ = 0 :=
      FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h)
    simp [h0]
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    apply FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
    simp only [map_mul]
    exact (div_eq_div_iff hq₁0 hq₂0).mp heq
  have hev : evalPolyAtX k n c p₁ * evalPolyAtX k n c q₂ =
      evalPolyAtX k n c p₂ * evalPolyAtX k n c q₁ := by
    simpa only [map_mul] using congrArg (evalPolyAtX k n c) hcross
  have hq₁' : algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c q₁) ≠ 0 := by
    intro h
    exact hq₁ (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h))
  have hq₂' : algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c q₂) ≠ 0 := by
    intro h
    exact hq₂ (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h))
  unfold evalFrac
  rw [div_eq_div_iff hq₁' hq₂', ← map_mul (algebraMap (Polynomial k) (RatFunc k)),
    ← map_mul (algebraMap (Polynomial k) (RatFunc k)), hev]

private def evalAtXFun (c : Fin n → k) (a : evalAtXSubalgebra k n c) : RatFunc k :=
  have h := (mem_evalAtXSubalgebra_iff k n c a).mp a.prop
  evalFrac k n c h.choose h.choose_spec.choose

private lemma evalAtXFun_eq (c : Fin n → k) (a : evalAtXSubalgebra k n c)
    (p q : ParamPoly k n) (hq : evalPolyAtX k n c q ≠ 0)
    (ha : (a : ParamRatFunc k n) =
      algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
        algebraMap (ParamPoly k n) (ParamRatFunc k n) q) :
    evalAtXFun k n c a = evalFrac k n c p q := by
  unfold evalAtXFun
  have h := ((mem_evalAtXSubalgebra_iff k n c a).mp a.prop).choose_spec.choose_spec
  exact evalFrac_eq k n c h.1 hq (h.2.symm.trans ha)

/-- Evaluation algebra homomorphism `evalAtXSubalgebra k n c →ₐ[k] k(t)` substituting `x = c`. -/
def evalAtXAlgHom (c : Fin n → k) : evalAtXSubalgebra k n c →ₐ[k] RatFunc k where
  toFun := evalAtXFun k n c
  map_one' := by
    rw [evalAtXFun_eq k n c 1 1 1 (by simp) (by simp)]
    simp [evalFrac]
  map_mul' a b := by
    rcases (mem_evalAtXSubalgebra_iff k n c a).mp a.prop with ⟨p₁, q₁, hq₁, ha⟩
    rcases (mem_evalAtXSubalgebra_iff k n c b).mp b.prop with ⟨p₂, q₂, hq₂, hb⟩
    rw [evalAtXFun_eq k n c a p₁ q₁ hq₁ ha, evalAtXFun_eq k n c b p₂ q₂ hq₂ hb]
    have hab : ((a * b : evalAtXSubalgebra k n c) : ParamRatFunc k n) =
        algebraMap (ParamPoly k n) (ParamRatFunc k n) (p₁ * p₂) /
          algebraMap (ParamPoly k n) (ParamRatFunc k n) (q₁ * q₂) := by
      change (a : ParamRatFunc k n) * (b : ParamRatFunc k n) = _
      rw [ha, hb, map_mul, map_mul]; ring
    rw [evalAtXFun_eq k n c (a * b) (p₁ * p₂) (q₁ * q₂) (by simp [mul_ne_zero hq₁ hq₂]) hab]
    simp only [evalFrac, map_mul]
    ring
  map_zero' := by
    rw [evalAtXFun_eq k n c 0 0 1 (by simp) (by simp)]
    simp [evalFrac]
  map_add' a b := by
    rcases (mem_evalAtXSubalgebra_iff k n c a).mp a.prop with ⟨p₁, q₁, hq₁, ha⟩
    rcases (mem_evalAtXSubalgebra_iff k n c b).mp b.prop with ⟨p₂, q₂, hq₂, hb⟩
    rw [evalAtXFun_eq k n c a p₁ q₁ hq₁ ha, evalAtXFun_eq k n c b p₂ q₂ hq₂ hb]
    have hq₁0 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q₁ ≠ 0 := by
      intro h; apply hq₁
      have h0 : q₁ = 0 :=
        FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h)
      simp [h0]
    have hq₂0 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q₂ ≠ 0 := by
      intro h; apply hq₂
      have h0 : q₂ = 0 :=
        FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h)
      simp [h0]
    have hab : ((a + b : evalAtXSubalgebra k n c) : ParamRatFunc k n) =
        algebraMap (ParamPoly k n) (ParamRatFunc k n) (p₁ * q₂ + p₂ * q₁) /
          algebraMap (ParamPoly k n) (ParamRatFunc k n) (q₁ * q₂) := by
      change (a : ParamRatFunc k n) + (b : ParamRatFunc k n) = _
      rw [ha, hb, map_add, map_mul, map_mul, map_mul]
      field_simp [hq₁0, hq₂0]
    rw [evalAtXFun_eq k n c (a + b) (p₁ * q₂ + p₂ * q₁) (q₁ * q₂)
      (by simp [mul_ne_zero hq₁ hq₂]) hab]
    have hq₁' : algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c q₁) ≠ 0 := by
      intro h
      exact hq₁ (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h))
    have hq₂' : algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c q₂) ≠ 0 := by
      intro h
      exact hq₂ (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h))
    simp only [evalFrac, map_add, map_mul]
    field_simp [hq₁', hq₂']
  commutes' r := by
    have hr : ((algebraMap k (evalAtXSubalgebra k n c) r : evalAtXSubalgebra k n c) :
        ParamRatFunc k n) =
        algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.C r) /
          algebraMap (ParamPoly k n) (ParamRatFunc k n) 1 := by
      simp [IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n)]
    rw [evalAtXFun_eq k n c (algebraMap k _ r) (MvPolynomial.C r) 1 (by simp) hr]
    simp [evalFrac, IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]

/-- Evaluation of a fraction `p / q` regular at `x = c`. -/
theorem evalAtXAlgHom_mk (c : Fin n → k) (p q : ParamPoly k n) (hq : evalPolyAtX k n c q ≠ 0) :
    evalAtXAlgHom k n c ⟨algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
        algebraMap (ParamPoly k n) (ParamRatFunc k n) q,
        (mem_evalAtXSubalgebra_iff k n c _).mpr ⟨p, q, hq, rfl⟩⟩ =
      algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c p) /
        algebraMap (Polynomial k) (RatFunc k) (evalPolyAtX k n c q) :=
  evalAtXFun_eq k n c _ p q hq rfl

/-- `evalAtXAlgHom c` is left inverse to `ratFuncToParam`. -/
theorem evalAtXAlgHom_ratFuncToParam (c : Fin n → k) (f : RatFunc k) :
    evalAtXAlgHom k n c ⟨ratFuncToParam k n f, ratFuncToParam_mem_evalAtXSubalgebra k n c f⟩ =
      f := by
  obtain ⟨p, q, hq_mem, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) f
  have hq0 : evalPolyAtX k n c (polyTToParam k n q) ≠ 0 := by
    simpa using mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
  have h1 : evalAtXAlgHom k n c
      ⟨ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) p /
        algebraMap (Polynomial k) (RatFunc k) q),
        ratFuncToParam_mem_evalAtXSubalgebra k n c _⟩ =
      evalFrac k n c (polyTToParam k n p) (polyTToParam k n q) :=
    evalAtXFun_eq k n c _ (polyTToParam k n p) (polyTToParam k n q) hq0
      (by simp only [map_div₀, ratFuncToParam_algebraMap])
  rw [h1]
  simp [evalFrac]

/-- `evalAtXAlgHom c` intertwines `∂_t` on `evalAtXSubalgebra k n c` with `ratFuncDerivT`. -/
theorem evalAtXAlgHom_derivT (c : Fin n → k) (a : evalAtXSubalgebra k n c) :
    evalAtXAlgHom k n c ⟨derivT k n a, derivT_mem_evalAtXSubalgebra k n c a.prop⟩ =
      ratFuncDerivT k (evalAtXAlgHom k n c a) := by
  rcases a with ⟨x, hmem⟩
  rcases (mem_evalAtXSubalgebra_iff k n c x).mp hmem with ⟨p, q, hq, rfl⟩
  have h1 := evalAtXFun_eq k n c
    ⟨derivT k n (algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
      algebraMap (ParamPoly k n) (ParamRatFunc k n) q),
      derivT_mem_evalAtXSubalgebra k n c ((mem_evalAtXSubalgebra_iff k n c _).mpr ⟨p, q, hq, rfl⟩)⟩
    (q * MvPolynomial.pderiv none p - p * MvPolynomial.pderiv none q) (q ^ 2)
    (by simp [pow_ne_zero 2 hq]) (by simp [derivation_div])
  have h2 := evalAtXFun_eq k n c
    ⟨algebraMap (ParamPoly k n) (ParamRatFunc k n) p /
      algebraMap (ParamPoly k n) (ParamRatFunc k n) q,
      (mem_evalAtXSubalgebra_iff k n c _).mpr ⟨p, q, hq, rfl⟩⟩ p q hq rfl
  change evalAtXFun k n c _ = ratFuncDerivT k (evalAtXFun k n c _)
  rw [h1, h2]
  simp [evalFrac, derivation_div, evalPolyAtX_pderiv_none]

/-- The subalgebra `k(t)[x₁, …, xₙ, 1/r] ⊆ K` generated over `k(t)` by `x₁, …, xₙ` and `1/r`. -/
def locSubalgebra (r : ParamPoly k n) : Subalgebra k (ParamRatFunc k n) :=
  Algebra.adjoin k
    (Set.range (ratFuncToParam k n) ∪ Set.range (varX k n) ∪
      {(algebraMap (ParamPoly k n) (ParamRatFunc k n) r)⁻¹})

/-- Every polynomial in `k[t, x₁, …, xₙ]` lies in `locSubalgebra k n r`. -/
theorem algebraMap_paramPoly_mem_locSubalgebra (r p : ParamPoly k n) :
    algebraMap (ParamPoly k n) (ParamRatFunc k n) p ∈ locSubalgebra k n r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.C a) =
        algebraMap k (ParamRatFunc k n) a := by
      rw [IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n)]; rfl
    rw [h]
    exact (locSubalgebra k n r).algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact (locSubalgebra k n r).add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine (locSubalgebra k n r).mul_mem hp ?_
    cases v with
    | none =>
      apply Algebra.subset_adjoin
      left; left
      refine ⟨algebraMap (Polynomial k) (RatFunc k) Polynomial.X, ?_⟩
      rw [ratFuncToParam_algebraMap, polyTToParam_X, polyT_eq]
    | some i =>
      apply Algebra.subset_adjoin
      left; right
      exact ⟨i, by rw [varX_eq, polyX_eq]⟩

/-- `k(t)` lies inside `locSubalgebra k n r`. -/
theorem ratFuncToParam_mem_locSubalgebra (r : ParamPoly k n) (f : RatFunc k) :
    ratFuncToParam k n f ∈ locSubalgebra k n r :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨f, rfl⟩))

/-- `locSubalgebra k n r` is closed under `∂_t`. -/
theorem derivT_mem_locSubalgebra (r : ParamPoly k n) {a : ParamRatFunc k n}
    (ha : a ∈ locSubalgebra k n r) :
    derivT k n a ∈ locSubalgebra k n r := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · rintro x ((⟨f, rfl⟩ | ⟨i, rfl⟩) | hx)
    · rw [derivT_ratFuncToParam]
      exact ratFuncToParam_mem_locSubalgebra k n r _
    · rw [derivT_varX]
      exact (locSubalgebra k n r).zero_mem
    · simp only [Set.mem_singleton_iff] at hx
      subst hx
      rw [derivation_inv, derivT_algebraMap, div_eq_mul_inv, ← inv_pow]
      exact (locSubalgebra k n r).mul_mem
        ((locSubalgebra k n r).neg_mem (algebraMap_paramPoly_mem_locSubalgebra k n r _))
        ((locSubalgebra k n r).pow_mem (Algebra.subset_adjoin (Or.inr rfl)) 2)
  · intro c
    rw [Derivation.map_algebraMap]
    exact (locSubalgebra k n r).zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact (locSubalgebra k n r).add_mem hx hy
  · intro x y hx' hy' hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (locSubalgebra k n r).add_mem
      ((locSubalgebra k n r).mul_mem hx' hy)
      ((locSubalgebra k n r).mul_mem hy' hx)

/-- If `r(c, t) ≠ 0`, then `k(t)[x, 1/r] ⊆ evalAtXSubalgebra k n c`. -/
theorem locSubalgebra_le_evalAtXSubalgebra (r : ParamPoly k n) (c : Fin n → k)
    (hr : evalPolyAtX k n c r ≠ 0) :
    locSubalgebra k n r ≤ evalAtXSubalgebra k n c := by
  refine Algebra.adjoin_le ?_
  rintro x ((⟨f, rfl⟩ | ⟨i, rfl⟩) | hx)
  · exact ratFuncToParam_mem_evalAtXSubalgebra k n c f
  · exact (mem_evalAtXSubalgebra_iff k n c _).mpr ⟨polyX k n i, 1, by simp, by simp [varX_eq]⟩
  · simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact (mem_evalAtXSubalgebra_iff k n c _).mpr ⟨1, r, hr, by rw [map_one, one_div]⟩

/-- Any finite family of elements in `K = k(t, x₁, …, xₙ)` lies in `k(t)[x, 1/r]` for some
nonzero polynomial `r ∈ k[t, x₁, …, xₙ]`. -/
theorem exists_locSubalgebra_mem {ι : Type*} (s : Finset ι) (f : ι → ParamRatFunc k n) :
    ∃ r : ParamPoly k n, r ≠ 0 ∧ ∀ i ∈ s, f i ∈ locSubalgebra k n r := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r₁, hr₁, hs₁⟩ := ih
    obtain ⟨p, q, hq_mem, hfa⟩ := IsFractionRing.div_surjective (A := ParamPoly k n) (f a)
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
    refine ⟨r₁ * q, mul_ne_zero hr₁ hq0, ?_⟩
    have hsub_r₁ : locSubalgebra k n r₁ ≤ locSubalgebra k n (r₁ * q) := by
      refine Algebra.adjoin_le ?_
      rintro x ((⟨g, rfl⟩ | ⟨i, rfl⟩) | hx)
      · exact ratFuncToParam_mem_locSubalgebra k n _ g
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · simp only [Set.mem_singleton_iff] at hx
        subst hx
        have hrq : (algebraMap (ParamPoly k n) (ParamRatFunc k n) r₁)⁻¹ =
            algebraMap (ParamPoly k n) (ParamRatFunc k n) q *
              (algebraMap (ParamPoly k n) (ParamRatFunc k n) (r₁ * q))⁻¹ := by
          have hq_alg : algebraMap (ParamPoly k n) (ParamRatFunc k n) q ≠ 0 := by
            intro h
            exact hq0 (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
              (by simpa using h))
          rw [map_mul, mul_inv]
          field_simp [hq_alg]
        rw [hrq]
        exact (locSubalgebra k n (r₁ * q)).mul_mem
          (algebraMap_paramPoly_mem_locSubalgebra k n _ _)
          (Algebra.subset_adjoin (Or.inr rfl))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [← hfa, div_eq_mul_inv]
      have hq_inv : (algebraMap (ParamPoly k n) (ParamRatFunc k n) q)⁻¹ =
          algebraMap (ParamPoly k n) (ParamRatFunc k n) r₁ *
            (algebraMap (ParamPoly k n) (ParamRatFunc k n) (r₁ * q))⁻¹ := by
        have hr₁_alg : algebraMap (ParamPoly k n) (ParamRatFunc k n) r₁ ≠ 0 := by
          intro h
          exact hr₁ (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
            (by simpa using h))
        rw [map_mul, mul_inv]
        field_simp [hr₁_alg]
      rw [hq_inv]
      exact (locSubalgebra k n (r₁ * q)).mul_mem
        (algebraMap_paramPoly_mem_locSubalgebra k n _ _)
        ((locSubalgebra k n (r₁ * q)).mul_mem
          (algebraMap_paramPoly_mem_locSubalgebra k n _ _)
          (Algebra.subset_adjoin (Or.inr rfl)))
    · exact hsub_r₁ (hs₁ i his)

end EvalAtX

end Papers.arxiv_2101_06576
