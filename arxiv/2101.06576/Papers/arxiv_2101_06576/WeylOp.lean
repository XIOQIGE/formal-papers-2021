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

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Papers.arxiv_2101_06576.DiffField

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Lex
import Mathlib.Tactic.Ring

/-!
# Multivariate Differential Operator Ring `𝔇 = K⟨∂_t, ∂_x⟩`

This module constructs the ring of linear differential operators `𝔇 = K⟨∂_t, ∂_{x_1}, …, ∂_{x_n}⟩`
(`DiffOpRing k n`) over `K = k(t, x₁, …, xₙ)` via its faithful representation on
`MvPolynomial (Option (Fin n)) K`, extracts unique left coefficients (`opCoeff`) in characteristic
zero, proves `NoZeroDivisors (DiffOpRing k n)`, and defines the canonical left action `opApply`
of `𝔇` on any differential field extension `DiffExtension k n U`.

Corresponds to Section 2 (`main.tex:229-237`) of `main.tex`
(`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open MvPolynomial

section ListProdHelpers

/-- Product of a list of pairwise-commuting powers adds exponents. -/
theorem list_prod_map_pow_add {R α : Type*} [Monoid R] (l : List α) (f : α → R)
    (hcomm : ∀ a b, Commute (f a) (f b)) (e₁ e₂ : α → ℕ) :
    (l.map fun a ↦ f a ^ (e₁ a + e₂ a)).prod =
      (l.map fun a ↦ f a ^ e₁ a).prod * (l.map fun a ↦ f a ^ e₂ a).prod := by
  have hcomm_prod : ∀ (x : α) (m : ℕ) (l' : List α) (e : α → ℕ),
      Commute (f x ^ m) (l'.map fun a ↦ f a ^ e a).prod := by
    intro x m l' e
    induction l' with
    | nil => simp [Commute.one_right]
    | cons y l'' ih =>
      rw [List.map_cons, List.prod_cons]
      exact ((hcomm x y).pow_left m |>.pow_right (e y)).mul_right ih
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [pow_add, ih]
    have hc := hcomm_prod a (e₂ a) l e₁
    calc
      f a ^ e₁ a * f a ^ e₂ a * ((l.map fun x ↦ f x ^ e₁ x).prod * (l.map fun x ↦ f x ^ e₂ x).prod)
        = f a ^ e₁ a * (f a ^ e₂ a * (l.map fun x ↦ f x ^ e₁ x).prod) *
            (l.map fun x ↦ f x ^ e₂ x).prod := by simp only [mul_assoc]
      _ = f a ^ e₁ a * ((l.map fun x ↦ f x ^ e₁ x).prod * f a ^ e₂ a) *
            (l.map fun x ↦ f x ^ e₂ x).prod := by rw [hc.eq]
      _ = (f a ^ e₁ a * (l.map fun x ↦ f x ^ e₁ x).prod) *
            (f a ^ e₂ a * (l.map fun x ↦ f x ^ e₂ x).prod) := by simp only [mul_assoc]

/-- Product of `f a ^ e a` over a nodup list where only `v ∈ l` may have nonzero exponent. -/
theorem list_prod_map_pow_single {R α : Type*} [Monoid R] [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → R) (v : α) (hv : v ∈ l) (m : ℕ) :
    (l.map fun a ↦ f a ^ (if a = v then m else 0)).prod = f v ^ m := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases hav : a = v
    · subst hav
      have htail : ∀ l' : List α, a ∉ l' →
          (l'.map fun x ↦ f x ^ (if x = a then m else 0)).prod = 1 := by
        intro l' hni
        induction l' with
        | nil => rfl
        | cons y l'' ihl'' =>
          have hya : y ≠ a := fun h ↦ hni (h ▸ List.mem_cons_self ..)
          rw [List.map_cons, List.prod_cons]
          simp only [hya, ↓reduceIte, pow_zero, one_mul]
          exact ihl'' (fun h ↦ hni (List.mem_cons_of_mem y h))
      rw [htail l hl.1]
      simp only [↓reduceIte, mul_one]
    · have hvl : v ∈ l := (List.mem_cons.mp hv).resolve_left (Ne.symm hav)
      rw [ih hl.2 hvl]
      simp only [hav, ↓reduceIte, pow_zero, one_mul]

end ListProdHelpers

section DiffOpConstruction

variable (k : Type*) [Field k] (n : ℕ)

/-- Auxiliary test polynomial ring `K[Z_t, Z_{x_1}, …, Z_{x_n}]` used to realize
`𝔇 = K⟨∂_t, ∂_x⟩` faithfully as a subalgebra of `k`-linear endomorphisms. -/
abbrev TestPoly := MvPolynomial (Option (Fin n)) (ParamRatFunc k n)

/-- Left multiplication by a scalar `a ∈ K` on `TestPoly k n`. -/
def testMulC (a : ParamRatFunc k n) : Module.End k (TestPoly k n) where
  toFun p := MvPolynomial.C a * p
  map_add' p q := mul_add _ _ _
  map_smul' c p := by
    simp only [RingHom.id_apply]
    have hc : MvPolynomial.C (algebraMap k (ParamRatFunc k n) c) =
        algebraMap k (TestPoly k n) c := rfl
    rw [Algebra.smul_def, Algebra.smul_def, ← hc]
    ring

/-- Coefficientwise application of a `k`-derivation `D` on `K` to `TestPoly k n`. -/
def testCoeffDeriv (D : Derivation k (ParamRatFunc k n) (ParamRatFunc k n)) :
    Module.End k (TestPoly k n) where
  toFun p := ∑ m ∈ p.support, MvPolynomial.monomial m (D (p.coeff m))
  map_add' p q := by
    classical
    let s := p.support ∪ q.support
    have hp : ∑ m ∈ p.support, MvPolynomial.monomial m (D (p.coeff m)) =
        ∑ m ∈ s, MvPolynomial.monomial m (D (p.coeff m)) := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hmp ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hmp, map_zero, map_zero]
    have hq : ∑ m ∈ q.support, MvPolynomial.monomial m (D (q.coeff m)) =
        ∑ m ∈ s, MvPolynomial.monomial m (D (q.coeff m)) := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hmq ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hmq, map_zero, map_zero]
    have hpq : ∑ m ∈ (p + q).support, MvPolynomial.monomial m (D ((p + q).coeff m)) =
        ∑ m ∈ s, MvPolynomial.monomial m (D ((p + q).coeff m)) := by
      refine Finset.sum_subset (Finsupp.support_add) fun m _ hmpq ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hmpq, map_zero, map_zero]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hca : (p + q).coeff m = p.coeff m + q.coeff m := rfl
    rw [hca, map_add, map_add]
  map_smul' c p := by
    classical
    have hsub : (c • p).support ⊆ p.support := Finsupp.support_smul
    have h1 : ∑ m ∈ (c • p).support, MvPolynomial.monomial m (D ((c • p).coeff m)) =
        ∑ m ∈ p.support, MvPolynomial.monomial m (D ((c • p).coeff m)) := by
      refine Finset.sum_subset hsub fun m _ hmc ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hmc, map_zero, map_zero]
    simp only [RingHom.id_apply]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_smul, D.map_smul, MvPolynomial.smul_monomial]

private lemma testCoeffDeriv_monomial
    (D : Derivation k (ParamRatFunc k n) (ParamRatFunc k n))
    (m : Option (Fin n) →₀ ℕ) (a : ParamRatFunc k n) :
    testCoeffDeriv k n D (MvPolynomial.monomial m a) = MvPolynomial.monomial m (D a) := by
  classical
  change ∑ m' ∈ (MvPolynomial.monomial m a).support,
      MvPolynomial.monomial m' (D ((MvPolynomial.monomial m a).coeff m')) = _
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (MvPolynomial.monomial m a).support = {m} := by
      ext m'
      rw [MvPolynomial.mem_support_iff, Finset.mem_singleton, MvPolynomial.coeff_monomial]
      by_cases h : m = m'
      · subst h; simp [ha]
      · simp [h, Ne.symm h]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]

private lemma testCoeffDeriv_C_mul
    (D : Derivation k (ParamRatFunc k n) (ParamRatFunc k n))
    (a : ParamRatFunc k n) (p : TestPoly k n) :
    testCoeffDeriv k n D (MvPolynomial.C a * p) =
      MvPolynomial.C (D a) * p + MvPolynomial.C a * testCoeffDeriv k n D p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [MvPolynomial.C_mul_monomial, testCoeffDeriv_monomial, testCoeffDeriv_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, add_comm, mul_comm b (D a)]
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, mul_add, map_add, mul_add]
    abel

private lemma testCoeffDeriv_comm_pderiv
    (D : Derivation k (ParamRatFunc k n) (ParamRatFunc k n))
    (v : Option (Fin n)) (p : TestPoly k n) :
    testCoeffDeriv k n D (MvPolynomial.pderiv v p) =
      MvPolynomial.pderiv v (testCoeffDeriv k n D p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.pderiv_monomial, testCoeffDeriv_monomial, testCoeffDeriv_monomial,
      MvPolynomial.pderiv_monomial, Derivation.leibniz]
    have hnat : D (m v : ParamRatFunc k n) = 0 := by
      rw [← nsmul_one, map_nsmul, Derivation.map_one_eq_zero, nsmul_zero]
    rw [hnat, smul_zero, zero_add, smul_eq_mul, mul_comm]
  | add p q hp hq =>
    simp only [map_add, hp, hq]

private lemma testCoeffDeriv_comm
    (D₁ D₂ : Derivation k (ParamRatFunc k n) (ParamRatFunc k n))
    (hcomm : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (p : TestPoly k n) :
    testCoeffDeriv k n D₁ (testCoeffDeriv k n D₂ p) =
      testCoeffDeriv k n D₂ (testCoeffDeriv k n D₁ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    simp only [testCoeffDeriv_monomial, hcomm]
  | add p q hp hq =>
    simp only [map_add, hp, hq]

/-- The partial derivative operator `∂_v` on `TestPoly k n`, combining `paramDeriv k n v` on
coefficients with `MvPolynomial.pderiv v` on the formal variables. -/
def testDerOp (v : Option (Fin n)) : Module.End k (TestPoly k n) :=
  testCoeffDeriv k n (paramDeriv k n v) +
    ((MvPolynomial.pderiv v (R := ParamRatFunc k n)).toLinearMap).restrictScalars k

private lemma testDerOp_mul_testMulC (v : Option (Fin n)) (a : ParamRatFunc k n) :
    testDerOp k n v * testMulC k n a =
      testMulC k n a * testDerOp k n v + testMulC k n (paramDeriv k n v a) := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 : (testDerOp k n v * testMulC k n a) p =
      testCoeffDeriv k n (paramDeriv k n v) (MvPolynomial.C a * p) +
        MvPolynomial.pderiv v (MvPolynomial.C a * p) := rfl
  have h2 : (testMulC k n a * testDerOp k n v + testMulC k n (paramDeriv k n v a)) p =
      MvPolynomial.C a * (testCoeffDeriv k n (paramDeriv k n v) p + MvPolynomial.pderiv v p) +
        MvPolynomial.C (paramDeriv k n v a) * p := rfl
  rw [h1, h2, testCoeffDeriv_C_mul, MvPolynomial.pderiv_C_mul, mul_add]
  abel

private lemma testDerOp_comm (u v : Option (Fin n)) :
    testDerOp k n u * testDerOp k n v = testDerOp k n v * testDerOp k n u := by
  refine LinearMap.ext fun p ↦ ?_
  change testDerOp k n u (testDerOp k n v p) = testDerOp k n v (testDerOp k n u p)
  simp only [testDerOp, LinearMap.add_apply, map_add, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe]
  rw [testCoeffDeriv_comm k n _ _ (paramDeriv_comm k n u v),
    testCoeffDeriv_comm_pderiv, testCoeffDeriv_comm_pderiv, MvPolynomial.pderiv_comm]
  abel

private lemma testMulC_mul (a b : ParamRatFunc k n) :
    testMulC k n a * testMulC k n b = testMulC k n (a * b) := by
  refine LinearMap.ext fun p ↦ ?_
  change MvPolynomial.C a * (MvPolynomial.C b * p) = MvPolynomial.C (a * b) * p
  rw [map_mul, mul_assoc]

private lemma testMulC_add (a b : ParamRatFunc k n) :
    testMulC k n a + testMulC k n b = testMulC k n (a + b) := by
  refine LinearMap.ext fun p ↦ ?_
  change MvPolynomial.C a * p + MvPolynomial.C b * p = MvPolynomial.C (a + b) * p
  rw [map_add, add_mul]

private lemma testMulC_one : testMulC k n 1 = 1 := by
  refine LinearMap.ext fun p ↦ ?_
  change MvPolynomial.C 1 * p = p
  simp

private lemma testMulC_zero : testMulC k n 0 = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  change MvPolynomial.C 0 * p = 0
  simp

/-- The ring of linear differential operators `𝔇 = K⟨∂_t, ∂_{x_1}, …, ∂_{x_n}⟩` over
`K = k(t, x₁, …, xₙ)`, realized as a `k`-subalgebra of `Module.End k (TestPoly k n)`. -/
def diffOpSubalg : Subalgebra k (Module.End k (TestPoly k n)) :=
  Algebra.adjoin k (Set.range (testMulC k n) ∪ Set.range (testDerOp k n))

/-- The type `𝔇 = K⟨∂_t, ∂_{x_1}, …, ∂_{x_n}⟩` of linear differential operators over `K`. -/
def DiffOpRing : Type _ := diffOpSubalg k n

instance instRingDiffOpRing : Ring (DiffOpRing k n) :=
  inferInstanceAs (Ring (diffOpSubalg k n))

instance instAlgebraDiffOpRing : Algebra k (DiffOpRing k n) :=
  inferInstanceAs (Algebra k (diffOpSubalg k n))

private def toEndHom : DiffOpRing k n →ₐ[k] Module.End k (TestPoly k n) :=
  (diffOpSubalg k n).val

/-- Embedding of scalar multiplication by `a ∈ K` into `DiffOpRing k n`. -/
def opC (a : ParamRatFunc k n) : DiffOpRing k n :=
  ⟨testMulC k n a, Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)⟩

/-- Partial derivative generator `∂_v` in `DiffOpRing k n`. -/
def opD (v : Option (Fin n)) : DiffOpRing k n :=
  ⟨testDerOp k n v, Algebra.subset_adjoin (Or.inr ⟨v, rfl⟩)⟩

/-- The derivation operator `∂_t` in `DiffOpRing k n`. -/
def opDT : DiffOpRing k n := opD k n none

/-- The derivation operator `∂_{x_i}` in `DiffOpRing k n`. -/
def opDX (i : Fin n) : DiffOpRing k n := opD k n (some i)

/-- The multiplication operator `t` in `DiffOpRing k n`. -/
def opT : DiffOpRing k n := opC k n (varT k n)

/-- The multiplication operator `x_i` in `DiffOpRing k n`. -/
def opX (i : Fin n) : DiffOpRing k n := opC k n (varX k n i)

theorem opDT_eq : opDT k n = opD k n none := by rfl

theorem opDX_eq (i : Fin n) : opDX k n i = opD k n (some i) := by rfl

theorem opT_eq : opT k n = opC k n (varT k n) := by rfl

theorem opX_eq (i : Fin n) : opX k n i = opC k n (varX k n i) := by rfl

/-- `opC` as a `k`-algebra homomorphism `K →ₐ[k] 𝔇`. -/
def opCAlgHom : ParamRatFunc k n →ₐ[k] DiffOpRing k n where
  toFun := opC k n
  map_one' := Subtype.ext (testMulC_one k n)
  map_mul' a b := Subtype.ext (testMulC_mul k n a b).symm
  map_zero' := Subtype.ext (testMulC_zero k n)
  map_add' a b := Subtype.ext (testMulC_add k n a b).symm
  commutes' c := by
    apply Subtype.ext
    refine LinearMap.ext fun p ↦ ?_
    change MvPolynomial.C (algebraMap k (ParamRatFunc k n) c) * p = c • p
    rw [Algebra.smul_def]
    rfl

@[simp]
theorem opC_zero : opC k n 0 = 0 := (opCAlgHom k n).map_zero

@[simp]
theorem opC_one : opC k n 1 = 1 := (opCAlgHom k n).map_one

@[simp]
theorem opC_add (a b : ParamRatFunc k n) : opC k n (a + b) = opC k n a + opC k n b :=
  (opCAlgHom k n).map_add a b

@[simp]
theorem opC_mul (a b : ParamRatFunc k n) : opC k n (a * b) = opC k n a * opC k n b :=
  (opCAlgHom k n).map_mul a b

@[simp]
theorem opC_neg (a : ParamRatFunc k n) : opC k n (-a) = -opC k n a :=
  (opCAlgHom k n).map_neg a

@[simp]
theorem opC_sub (a b : ParamRatFunc k n) : opC k n (a - b) = opC k n a - opC k n b :=
  (opCAlgHom k n).map_sub a b

@[simp]
theorem opC_pow (a : ParamRatFunc k n) (m : ℕ) : opC k n (a ^ m) = opC k n a ^ m :=
  (opCAlgHom k n).map_pow a m

theorem opCAlgHom_apply (a : ParamRatFunc k n) : opCAlgHom k n a = opC k n a := by rfl

/-- Fundamental differential commutation relation `∂_v * a = a * ∂_v + ∂_v(a)` in `𝔇`. -/
theorem opD_mul_opC (v : Option (Fin n)) (a : ParamRatFunc k n) :
    opD k n v * opC k n a = opC k n a * opD k n v + opC k n (paramDeriv k n v a) :=
  Subtype.ext (testDerOp_mul_testMulC k n v a)

/-- Partial derivative operators commute pairwise in `𝔇`. -/
theorem opD_comm (u v : Option (Fin n)) :
    opD k n u * opD k n v = opD k n v * opD k n u :=
  Subtype.ext (testDerOp_comm k n u v)

/-- Canonical ordered list of all variables `[none, some 0, …, some (n - 1)]`. -/
def allVarList (n : ℕ) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem allVarList_nodup (n : ℕ) : (allVarList n).Nodup := by
  unfold allVarList
  rw [List.nodup_cons]
  refine ⟨by simp, List.Nodup.map (Option.some_injective _) (List.nodup_finRange n)⟩

theorem mem_allVarList (n : ℕ) (v : Option (Fin n)) : v ∈ allVarList n := by
  unfold allVarList
  cases v with
  | none => exact List.mem_cons_self ..
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Multi-index derivative monomial `∂^β = ∂_t^{β none} ∂_{x_0}^{β 0} ⋯ ∂_{x_{n-1}}^{β (n-1)}`. -/
def opDPow (β : Option (Fin n) →₀ ℕ) : DiffOpRing k n :=
  ((allVarList n).map fun v ↦ opD k n v ^ β v).prod

@[simp]
theorem opDPow_zero : opDPow k n 0 = 1 := by
  unfold opDPow
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero]
  have h : ∀ l : List (Option (Fin n)), (l.map fun _ ↦ (1 : DiffOpRing k n)).prod = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.map_cons, List.prod_cons, one_mul, ih]
  exact h (allVarList n)

@[simp]
theorem opDPow_single (v : Option (Fin n)) (m : ℕ) :
    opDPow k n (Finsupp.single v m) = opD k n v ^ m := by
  classical
  unfold opDPow
  have hfun : (fun a : Option (Fin n) ↦ opD k n a ^ (Finsupp.single v m) a) =
      (fun a ↦ opD k n a ^ (if a = v then m else 0)) := by
    funext a
    rw [Finsupp.single_apply]
    by_cases h : a = v <;> simp [h, Ne.symm]
  rw [hfun]
  exact list_prod_map_pow_single (allVarList n) (allVarList_nodup n) (opD k n) v
    (mem_allVarList n v) m

/-- Product of multi-index derivative monomials adds exponents. -/
theorem opDPow_add (β γ : Option (Fin n) →₀ ℕ) :
    opDPow k n (β + γ) = opDPow k n β * opDPow k n γ := by
  unfold opDPow
  simpa only [Finsupp.add_apply] using
    list_prod_map_pow_add (allVarList n) (opD k n) (fun u v ↦ opD_comm k n u v) β γ

theorem opD_mul_opDPow (v : Option (Fin n)) (β : Option (Fin n) →₀ ℕ) :
    opD k n v * opDPow k n β = opDPow k n (Finsupp.single v 1 + β) := by
  rw [opDPow_add, opDPow_single, pow_one]

/-- Every element of `DiffOpRing k n` is a finite left-linear combination
`∑ β, opC (a β) * opDPow β`. -/
theorem exists_left_normal_form (P : DiffOpRing k n) :
    ∃ c : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n,
      P = c.sum fun β a ↦ opC k n a * opDPow k n β := by
  classical
  let S : Set (Module.End k (TestPoly k n)) :=
    { T | ∃ c : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n,
      T = c.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β) }
  have hmul_D : ∀ (v : Option (Fin n)) (c : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n),
      ∃ c' : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n,
        testDerOp k n v *
            (c.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β)) =
          c'.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β) := by
    intro v c
    induction c using Finsupp.induction with
    | zero => exact ⟨0, by simp⟩
    | single_add β a c hβ ha ih =>
      obtain ⟨c₁, hc₁⟩ := ih
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp [testMulC_zero])
        (fun _ _ _ ↦ by rw [← testMulC_add, add_mul]),
        Finsupp.sum_single_index (by simp [testMulC_zero]), mul_add, hc₁]
      have hterm : testDerOp k n v *
          (testMulC k n a * toEndHom k n (opDPow k n β)) =
          testMulC k n a * toEndHom k n (opDPow k n (Finsupp.single v 1 + β)) +
          testMulC k n (paramDeriv k n v a) * toEndHom k n (opDPow k n β) := by
        rw [← mul_assoc, testDerOp_mul_testMulC, add_mul, mul_assoc]
        have hstep : testDerOp k n v * toEndHom k n (opDPow k n β) =
            toEndHom k n (opDPow k n (Finsupp.single v 1 + β)) :=
          (map_mul (toEndHom k n) (opD k n v) (opDPow k n β)).symm.trans
            (congrArg (toEndHom k n) (opD_mul_opDPow k n v β))
        rw [hstep]
      refine ⟨Finsupp.single (Finsupp.single v 1 + β) a +
        Finsupp.single β (paramDeriv k n v a) + c₁, ?_⟩
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp [testMulC_zero])
        (fun _ _ _ ↦ by rw [← testMulC_add, add_mul]),
        Finsupp.sum_add_index' (fun _ ↦ by simp [testMulC_zero])
        (fun _ _ _ ↦ by rw [← testMulC_add, add_mul]),
        Finsupp.sum_single_index (by simp [testMulC_zero]),
        Finsupp.sum_single_index (by simp [testMulC_zero]), hterm]
  have hmul_DPow : ∀ (γ : Option (Fin n) →₀ ℕ) (c : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n),
      ∃ c' : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n,
        toEndHom k n (opDPow k n γ) *
            (c.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β)) =
          c'.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β) := by
    intro γ
    induction γ using Finsupp.induction with
    | zero => intro c; exact ⟨c, by simp [opDPow_zero]⟩
    | single_add v m γ hv hm ih =>
      intro c
      have hpow : ∀ t : ℕ, ∀ c₀ : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n,
          ∃ c₁ : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n,
            (testDerOp k n v ^ t) *
              (c₀.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β)) =
            c₁.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β) := by
        intro t
        induction t with
        | zero => intro c₀; exact ⟨c₀, by simp⟩
        | succ t iht =>
          intro c₀
          obtain ⟨c₁, hc₁⟩ := iht c₀
          obtain ⟨c₂, hc₂⟩ := hmul_D v c₁
          exact ⟨c₂, by rw [pow_succ', mul_assoc, hc₁, hc₂]⟩
      obtain ⟨c₁, hc₁⟩ := ih c
      obtain ⟨c₂, hc₂⟩ := hpow m c₁
      refine ⟨c₂, ?_⟩
      have hsplit : toEndHom k n (opDPow k n (Finsupp.single v m + γ)) =
          (testDerOp k n v ^ m) * toEndHom k n (opDPow k n γ) := by
        rw [opDPow_add, opDPow_single, map_mul, map_pow]
        rfl
      rw [hsplit, mul_assoc, hc₁, hc₂]
  have hsub : diffOpSubalg k n ≤
      { carrier := S
        zero_mem' := ⟨0, by simp⟩
        one_mem' := ⟨Finsupp.single 0 1, by
          rw [Finsupp.sum_single_index (by simp [testMulC_zero]), opDPow_zero, map_one,
            testMulC_one]
          exact (mul_one _).symm⟩
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by
            rw [Finsupp.sum_add_index' (fun _ ↦ by simp [testMulC_zero])
              (fun _ _ _ ↦ by rw [← testMulC_add, add_mul])]⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          induction c₁ using Finsupp.induction with
          | zero => exact ⟨0, by simp⟩
          | single_add γ a c₁ hγ ha ih =>
            obtain ⟨c₃, hc₃⟩ := ih
            obtain ⟨c₄, hc₄⟩ := hmul_DPow γ c₂
            refine ⟨a • c₄ + c₃, ?_⟩
            rw [Finsupp.sum_add_index' (fun _ ↦ by simp [testMulC_zero])
              (fun _ _ _ ↦ by rw [← testMulC_add, add_mul]),
              Finsupp.sum_single_index (by simp [testMulC_zero]),
              add_mul, mul_assoc, hc₄, hc₃]
            rw [Finsupp.sum_add_index' (fun _ ↦ by simp [testMulC_zero])
              (fun _ _ _ ↦ by rw [← testMulC_add, add_mul])]
            congr 1
            rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [testMulC_zero])]
            simp only [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [← mul_assoc, testMulC_mul, smul_eq_mul]
        algebraMap_mem' := fun r ↦ ⟨Finsupp.single 0 (algebraMap k (ParamRatFunc k n) r), by
          rw [Finsupp.sum_single_index (by simp [testMulC_zero]), opDPow_zero, map_one, mul_one]
          refine LinearMap.ext fun p ↦ ?_
          change r • p = MvPolynomial.C (algebraMap k (ParamRatFunc k n) r) * p
          rw [Algebra.smul_def]; rfl⟩ : Subalgebra k (Module.End k (TestPoly k n)) } := by
    refine Algebra.adjoin_le ?_
    rintro T (⟨a, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨Finsupp.single 0 a, by
        rw [Finsupp.sum_single_index (by simp [testMulC_zero]), opDPow_zero, map_one, mul_one]⟩
    · exact ⟨Finsupp.single (Finsupp.single v 1) 1, by
        rw [Finsupp.sum_single_index (by simp [testMulC_zero]), testMulC_one, one_mul,
          opDPow_single, pow_one]; rfl⟩
  obtain ⟨c, hc⟩ := hsub P.prop
  refine ⟨c, Subtype.ext ?_⟩
  change toEndHom k n P = toEndHom k n (c.sum fun β a ↦ opC k n a * opDPow k n β)
  rw [Finsupp.sum, map_sum]
  exact hc.trans (by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul]; rfl)

/-- The unique left coefficient of `∂^α` in `P ∈ DiffOpRing k n` (valid in characteristic zero). -/
def opCoeff (P : DiffOpRing k n) (α : Option (Fin n) →₀ ℕ) : ParamRatFunc k n :=
  (∏ v : Option (Fin n), ((α v).factorial : ParamRatFunc k n))⁻¹ *
    ((toEndHom k n P) (MvPolynomial.monomial α 1)).coeff 0

/-- Canonical finitely supported left-coefficient function of `P ∈ DiffOpRing k n`. -/
def opToFinsupp (P : DiffOpRing k n) : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n :=
  (exists_left_normal_form k n P).choose

/-- Every `P ∈ DiffOpRing k n` equals the sum of its left-coefficient terms. -/
theorem op_eq_sum_opCoeff (P : DiffOpRing k n) :
    P = (opToFinsupp k n P).sum fun β a ↦ opC k n a * opDPow k n β :=
  (exists_left_normal_form k n P).choose_spec

@[simp]
theorem opCoeff_zero (α : Option (Fin n) →₀ ℕ) : opCoeff k n 0 α = 0 := by
  simp [opCoeff]

@[simp]
theorem opCoeff_add (P Q : DiffOpRing k n) (α : Option (Fin n) →₀ ℕ) :
    opCoeff k n (P + Q) α = opCoeff k n P α + opCoeff k n Q α := by
  simp [opCoeff, mul_add]

@[simp]
theorem opCoeff_smul (c : k) (P : DiffOpRing k n) (α : Option (Fin n) →₀ ℕ) :
    opCoeff k n (c • P) α = c • opCoeff k n P α := by
  simp only [opCoeff, map_smul, LinearMap.smul_apply]
  rw [MvPolynomial.coeff_smul, Algebra.smul_def, Algebra.smul_def]
  ring

@[simp]
theorem opCoeff_opC_mul (a : ParamRatFunc k n) (P : DiffOpRing k n) (α : Option (Fin n) →₀ ℕ) :
    opCoeff k n (opC k n a * P) α = a * opCoeff k n P α := by
  simp only [opCoeff, map_mul]
  change (∏ v, ((α v).factorial : ParamRatFunc k n))⁻¹ *
    (MvPolynomial.C a * (toEndHom k n P) (MvPolynomial.monomial α 1)).coeff 0 = _
  rw [MvPolynomial.coeff_C_mul]
  ring

section NormalFormCharZero

private lemma testDerOp_pow_monomial (v : Option (Fin n)) (m : ℕ)
    (α : Option (Fin n) →₀ ℕ) (a : ParamRatFunc k n) (ha : ∀ u, paramDeriv k n u a = 0) :
    (testDerOp k n v ^ m) (MvPolynomial.monomial α a) =
      (MvPolynomial.pderiv v : TestPoly k n → TestPoly k n)^[m] (MvPolynomial.monomial α a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change testDerOp k n v ((testDerOp k n v ^ m) (MvPolynomial.monomial α a)) = _
    rw [ih, Function.iterate_succ_apply']
    have hcoeff_zero : ∀ p : TestPoly k n,
        (∀ β, paramDeriv k n v (p.coeff β) = 0) →
        testDerOp k n v p = MvPolynomial.pderiv v p := by
      intro p hp
      simp only [testDerOp, LinearMap.add_apply, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe]
      have hcd : testCoeffDeriv k n (paramDeriv k n v) p = 0 := by
        change ∑ m ∈ p.support, MvPolynomial.monomial m (paramDeriv k n v (p.coeff m)) = 0
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hp m, map_zero]
      rw [hcd, zero_add]
    apply hcoeff_zero
    have hiter_const : ∀ t : ℕ, ∀ β,
        paramDeriv k n v
          (((MvPolynomial.pderiv v : TestPoly k n → TestPoly k n)^[t]
            (MvPolynomial.monomial α a)).coeff β) = 0 := by
      intro t
      induction t with
      | zero =>
        intro β
        rw [Function.iterate_zero_apply, MvPolynomial.coeff_monomial]
        split_ifs
        · exact ha v
        · exact map_zero _
      | succ t iht =>
        intro β
        rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, Derivation.leibniz]
        have hnat : paramDeriv k n v ((β v : ParamRatFunc k n) + 1) = 0 := by
          rw [map_add, Derivation.map_one_eq_zero, add_zero, ← nsmul_one, map_nsmul,
            Derivation.map_one_eq_zero, nsmul_zero]
        rw [iht, hnat, smul_zero, smul_zero, add_zero]
    exact hiter_const m

private lemma pderiv_iter_monomial (v : Option (Fin n)) (m : ℕ)
    (α : Option (Fin n) →₀ ℕ) (a : ParamRatFunc k n) :
    (MvPolynomial.pderiv v : TestPoly k n → TestPoly k n)^[m] (MvPolynomial.monomial α a) =
      if m ≤ α v then
        MvPolynomial.monomial (α - Finsupp.single v m)
          (a * ((α v).descFactorial m : ParamRatFunc k n))
      else 0 := by
  induction m generalizing α a with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_monomial]
    by_cases h0 : α v = 0
    · have hlt : ¬ m + 1 ≤ α v := by omega
      rw [h0, Nat.cast_zero, mul_zero, map_zero]
      have hzero : (MvPolynomial.pderiv v : TestPoly k n → TestPoly k n)^[m] 0 = 0 := by
        clear ih h0 hlt
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
      rw [hzero]
      simp
    · rw [ih]
      have hsub_v : (α - Finsupp.single v 1 : Option (Fin n) →₀ ℕ) v = α v - 1 := by simp
      by_cases hm : m + 1 ≤ α v
      · have hm' : m ≤ (α - Finsupp.single v 1 : Option (Fin n) →₀ ℕ) v := by rw [hsub_v]; omega
        simp only [hm, hm', ↓reduceIte]
        have hsub : α - Finsupp.single v 1 - Finsupp.single v m = α - Finsupp.single v (m + 1) := by
          ext u
          by_cases hu : u = v
          · subst hu; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hu, ↓reduceIte]; omega
        rw [hsub, hsub_v, mul_assoc]
        congr 1
        have hdesc : ∀ (r t : ℕ), 1 ≤ r →
            r * (r - 1).descFactorial t = r.descFactorial (t + 1) := by
          intro r t hr
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, ← iht]
            have hsub1 : r - 1 - t = r - (t + 1) := by omega
            rw [hsub1]
            ring
        rw [← Nat.cast_mul, hdesc (α v) m (by omega)]
      · have hm' : ¬ m ≤ (α - Finsupp.single v 1 : Option (Fin n) →₀ ℕ) v := by rw [hsub_v]; omega
        simp only [hm, hm', ↓reduceIte]

private lemma opDPow_monomial_one_coeff_zero (β α : Option (Fin n) →₀ ℕ) :
    ((toEndHom k n (opDPow k n β))
        (MvPolynomial.monomial α (1 : ParamRatFunc k n))).coeff 0 =
      if β = α then ∏ v : Option (Fin n), ((α v).factorial : ParamRatFunc k n) else 0 := by
  classical
  have hfold : ∀ (l : List (Option (Fin n))) (γ : Option (Fin n) →₀ ℕ) (a : ParamRatFunc k n),
      l.Nodup → (∀ u, paramDeriv k n u a = 0) →
      (l.map fun v ↦ testDerOp k n v ^ β v).prod (MvPolynomial.monomial γ a) =
        if ∀ v ∈ l, β v ≤ γ v then
          MvPolynomial.monomial (γ - (l.map fun v ↦ Finsupp.single v (β v)).sum)
            (a * (l.map fun v ↦ ((γ v).descFactorial (β v) : ParamRatFunc k n)).prod)
        else 0 := by
    intro l
    induction l with
    | nil => intro γ a _ _; simp
    | cons v l ih =>
      intro γ a hnodup ha
      rw [List.nodup_cons] at hnodup
      rw [List.map_cons, List.prod_cons]
      change (testDerOp k n v ^ β v) ((l.map fun v ↦ testDerOp k n v ^ β v).prod _) = _
      rw [ih γ a hnodup.2 ha]
      by_cases hl : ∀ u ∈ l, β u ≤ γ u
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
        have hconst : ∀ u, paramDeriv k n u
            (a * (l.map fun w ↦ ((γ w).descFactorial (β w) : ParamRatFunc k n)).prod) = 0 := by
          intro u
          rw [Derivation.leibniz, ha u, smul_zero, add_zero]
          have hprod_nat : (l.map fun w ↦ ((γ w).descFactorial (β w) : ParamRatFunc k n)).prod =
              (((l.map fun w ↦ (γ w).descFactorial (β w)).prod : ℕ) : ParamRatFunc k n) := by
            clear ih hl hnodup
            induction l with
            | nil => simp
            | cons w l' ihl' => simp [ihl']
          rw [hprod_nat, ← nsmul_one, map_nsmul, Derivation.map_one_eq_zero, nsmul_zero, smul_zero]
        rw [testDerOp_pow_monomial k n v (β v) _ _ hconst, pderiv_iter_monomial]
        have hsum_v : (l.map fun w ↦ Finsupp.single w (β w)).sum v = 0 := by
          have hni := hnodup.1
          clear ih hl hconst hnodup
          induction l with
          | nil => simp
          | cons w l' ihl' =>
            have hvw : w ≠ v := fun h ↦ hni (h ▸ List.mem_cons_self ..)
            simp [List.map_cons, List.sum_cons, Finsupp.single_eq_of_ne (Ne.symm hvw),
              ihl' (fun h ↦ hni (List.mem_cons_of_mem w h))]
        have hv_val : (γ - (l.map fun w ↦ Finsupp.single w (β w)).sum) v = γ v := by
          simp [hsum_v]
        rw [hv_val]
        by_cases hbv : β v ≤ γ v
        · have hall : ∀ u ∈ v :: l, β u ≤ γ u := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hul
            · exact hbv
            · exact hl u hul
          rw [ite_eq_left_iff.mpr fun h ↦ (h hbv).elim, ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
          simp only [List.map_cons, List.sum_cons, List.prod_cons]
          have hsub : γ - (l.map fun w ↦ Finsupp.single w (β w)).sum - Finsupp.single v (β v) =
              γ - (Finsupp.single v (β v) + (l.map fun w ↦ Finsupp.single w (β w)).sum) := by
            ext u
            simp only [Finsupp.tsub_apply, Finsupp.add_apply]
            omega
          rw [hsub]
          congr 1
          ring
        · have hnot : ¬ ∀ u ∈ v :: l, β u ≤ γ u :=
            fun h ↦ hbv (h v (List.mem_cons_self ..))
          rw [ite_eq_right_iff.mpr fun h ↦ (hbv h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      · have hnot : ¬ ∀ u ∈ v :: l, β u ≤ γ u :=
          fun h ↦ hl fun u hu ↦ h u (List.mem_cons_of_mem v hu)
        rw [ite_eq_right_iff.mpr fun h ↦ (hl h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
          map_zero]
  have hval : toEndHom k n (opDPow k n β) =
      ((allVarList n).map fun v ↦ testDerOp k n v ^ β v).prod := by
    unfold opDPow
    refine (map_list_prod (toEndHom k n)
      ((allVarList n).map fun v ↦ opD k n v ^ β v)).trans ?_
    rw [List.map_map]
    congr 1
  rw [hval, hfold (allVarList n) α 1 (allVarList_nodup n) (fun _ ↦ Derivation.map_one_eq_zero _)]
  have hsum_single : ((allVarList n).map fun v ↦ Finsupp.single v (β v)).sum = β := by
    have hfin : ((allVarList n).map fun v ↦ Finsupp.single v (β v)).sum =
        ∑ v ∈ (allVarList n).toFinset, Finsupp.single v (β v) := by
      rw [← List.sum_toFinset _ (allVarList_nodup n)]
    have hto : (allVarList n).toFinset = Finset.univ := by
      ext v; simp [mem_allVarList]
    rw [hfin, hto]
    ext u
    have hsum_app : ∀ (s : Finset (Option (Fin n))) (f : Option (Fin n) → Option (Fin n) →₀ ℕ),
        (∑ v ∈ s, f v) u = ∑ v ∈ s, f v u := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finsupp.add_apply, ihs, Finset.sum_insert ha]
    rw [hsum_app]
    simp [Finsupp.single_apply]
  have hprod_fin : ((allVarList n).map fun v ↦
      ((α v).descFactorial (β v) : ParamRatFunc k n)).prod =
      ∏ v : Option (Fin n), ((α v).descFactorial (β v) : ParamRatFunc k n) := by
    have hfin := List.prod_toFinset (fun v ↦ ((α v).descFactorial (β v) : ParamRatFunc k n))
      (allVarList_nodup n)
    have hto : (allVarList n).toFinset = Finset.univ := by
      ext v; simp [mem_allVarList]
    rw [← hfin, hto]
  rw [hsum_single, hprod_fin, one_mul]
  by_cases hle : ∀ v ∈ allVarList n, β v ≤ α v
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, MvPolynomial.coeff_monomial]
    by_cases hβα : β = α
    · subst hβα
      simp only [tsub_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Nat.descFactorial_self]
    · have hne0 : α - β ≠ 0 := by
        intro h0
        apply hβα
        ext v
        have h2 : α v - β v = 0 := by
          have := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f v) h0
          simpa using this
        have := hle v (mem_allVarList n v)
        omega
      simp [hne0, hβα]
  · have hβα : β ≠ α := by
      intro h; subst h; exact hle fun _ _ ↦ le_rfl
    simp [hle, hβα]

variable [CharZero k]

/-- Left coefficients of a finite normal-form sum recover the summand coefficients. -/
theorem opCoeff_sum (c : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n) (α : Option (Fin n) →₀ ℕ) :
    opCoeff k n (c.sum fun β a ↦ opC k n a * opDPow k n β) α = c α := by
  classical
  unfold opCoeff
  have hcoe : toEndHom k n (c.sum fun β a ↦ opC k n a * opDPow k n β) =
      c.sum fun β a ↦ testMulC k n a * toEndHom k n (opDPow k n β) := by
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul]; rfl
  rw [hcoe, Finsupp.sum, LinearMap.sum_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ β ∈ c.support,
      ((testMulC k n (c β) * toEndHom k n (opDPow k n β))
          (MvPolynomial.monomial α 1)).coeff 0 =
        if β = α then c α * ∏ v : Option (Fin n), ((α v).factorial : ParamRatFunc k n)
        else 0 := by
    intro β _
    change (MvPolynomial.C (c β) *
      (toEndHom k n (opDPow k n β)) (MvPolynomial.monomial α 1)).coeff 0 = _
    rw [MvPolynomial.coeff_C_mul, opDPow_monomial_one_coeff_zero]
    split_ifs with h
    · subst h; rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support α]
  have hfac : (∏ v : Option (Fin n), ((α v).factorial : ParamRatFunc k n)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ ?_
    have hk : ((α v).factorial : k) = 0 :=
      (algebraMap k (ParamRatFunc k n)).injective (by simpa using h0)
    exact Nat.factorial_ne_zero (α v) (Nat.cast_eq_zero.mp hk)
  split_ifs with hα
  · rw [mul_comm (c α), ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  · simp [Finsupp.notMem_support_iff.mp hα]

theorem opToFinsupp_apply (P : DiffOpRing k n) (α : Option (Fin n) →₀ ℕ) :
    opToFinsupp k n P α = opCoeff k n P α := by
  have h := (exists_left_normal_form k n P).choose_spec
  conv_rhs => rw [h]
  exact (opCoeff_sum k n _ α).symm

/-- Two differential operators in `𝔇` are equal iff all their left coefficients agree. -/
@[ext]
theorem diffOpRing_ext {P Q : DiffOpRing k n}
    (h : ∀ α, opCoeff k n P α = opCoeff k n Q α) : P = Q := by
  have hf : opToFinsupp k n P = opToFinsupp k n Q := by
    ext α
    rw [opToFinsupp_apply, opToFinsupp_apply, h α]
  rw [op_eq_sum_opCoeff k n P, op_eq_sum_opCoeff k n Q, hf]

theorem opCoeff_opC_mul_opDPow (a : ParamRatFunc k n) (β α : Option (Fin n) →₀ ℕ) :
    opCoeff k n (opC k n a * opDPow k n β) α = if β = α then a else 0 := by
  classical
  have h := opCoeff_sum k n (Finsupp.single β a) α
  rw [Finsupp.sum_single_index (by simp)] at h
  rw [h, Finsupp.single_apply]

theorem opCoeff_opC_mul_opDPow_self (a : ParamRatFunc k n) (β : Option (Fin n) →₀ ℕ) :
    opCoeff k n (opC k n a * opDPow k n β) β = a := by
  rw [opCoeff_opC_mul_opDPow]
  simp only [↓reduceIte]

theorem opCoeff_opC (a : ParamRatFunc k n) (α : Option (Fin n) →₀ ℕ) :
    opCoeff k n (opC k n a) α = if α = 0 then a else 0 := by
  have h := opCoeff_opC_mul_opDPow k n a 0 α
  rw [opDPow_zero, mul_one] at h
  rw [h]
  by_cases h0 : α = 0 <;> simp [h0, Ne.symm]

theorem opC_injective : Function.Injective (opC k n) := by
  intro a b h
  have := congrArg (fun P ↦ opCoeff k n P 0) h
  simpa [opCoeff_opC] using this

instance instNontrivialDiffOpRing : Nontrivial (DiffOpRing k n) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (opC_injective k n (by simpa using h))⟩⟩

/-- Left coefficient of `opDPow k n γ * opC k n a` has support bounded coordinatewise by `γ`,
with top coefficient `a` at `γ`. -/
theorem opCoeff_opDPow_mul_opC_le (γ : Option (Fin n) →₀ ℕ) (a : ParamRatFunc k n) :
    (∀ α, opCoeff k n (opDPow k n γ * opC k n a) α ≠ 0 → α ≤ γ) ∧
      opCoeff k n (opDPow k n γ * opC k n a) γ = a := by
  classical
  induction γ using Finsupp.induction generalizing a with
  | zero =>
    refine ⟨fun α hα ↦ ?_, by simp [opCoeff_opC]⟩
    rw [opDPow_zero, one_mul, opCoeff_opC] at hα
    by_cases h0 : α = 0
    · subst h0; exact le_rfl
    · simp [h0] at hα
  | single_add v m γ hv hm ih =>
    have hstep : ∀ (δ : Option (Fin n) →₀ ℕ) (P : DiffOpRing k n) (b : ParamRatFunc k n),
        (∀ α, opCoeff k n P α ≠ 0 → α ≤ δ) → opCoeff k n P δ = b →
        (∀ α, opCoeff k n (opD k n v * P) α ≠ 0 → α ≤ Finsupp.single v 1 + δ) ∧
          opCoeff k n (opD k n v * P) (Finsupp.single v 1 + δ) = b := by
      intro δ P b hle htop
      have hexp := op_eq_sum_opCoeff k n P
      have hmul_sum : opD k n v * P =
          (opToFinsupp k n P).sum fun β c ↦
            opC k n c * opDPow k n (Finsupp.single v 1 + β) +
              opC k n (paramDeriv k n v c) * opDPow k n β := by
        conv_lhs => rw [hexp]
        rw [Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← mul_assoc, opD_mul_opC, add_mul, mul_assoc, opD_mul_opDPow]
      have hcoeff_DP : ∀ α, opCoeff k n (opD k n v * P) α =
          ∑ β ∈ (opToFinsupp k n P).support,
            ((if Finsupp.single v 1 + β = α then opCoeff k n P β else 0) +
              (if β = α then paramDeriv k n v (opCoeff k n P β) else 0)) := by
        intro α
        rw [hmul_sum, Finsupp.sum]
        have hlin : ∀ (s : Finset (Option (Fin n) →₀ ℕ))
            (f : (Option (Fin n) →₀ ℕ) → DiffOpRing k n),
            opCoeff k n (∑ i ∈ s, f i) α = ∑ i ∈ s, opCoeff k n (f i) α := by
          intro s f
          induction s using Finset.induction with
          | empty => simp
          | insert x s hx ihs => rw [Finset.sum_insert hx, opCoeff_add, ihs, Finset.sum_insert hx]
        rw [hlin]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [opCoeff_add, opCoeff_opC_mul_opDPow, opCoeff_opC_mul_opDPow, opToFinsupp_apply]
      constructor
      · intro α hα
        rw [hcoeff_DP] at hα
        obtain ⟨β, hβs, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
        have hβne' : opCoeff k n P β ≠ 0 := by
          rw [← opToFinsupp_apply]; exact Finsupp.mem_support_iff.mp hβs
        have hβle : β ≤ δ := hle β hβne'
        by_cases h1 : Finsupp.single v 1 + β = α
        · rw [← h1]; exact add_le_add le_rfl hβle
        · by_cases h2 : β = α
          · rw [← h2]; exact hβle.trans le_add_self
          · simp [h1, h2] at hβne
      · rw [hcoeff_DP]
        have hterm : ∀ β ∈ (opToFinsupp k n P).support,
            ((if Finsupp.single v 1 + β = Finsupp.single v 1 + δ then opCoeff k n P β else 0) +
              (if β = Finsupp.single v 1 + δ then paramDeriv k n v (opCoeff k n P β) else 0)) =
            if β = δ then opCoeff k n P δ else 0 := by
          intro β hβs
          have hβle : β ≤ δ :=
            hle β (by rw [← opToFinsupp_apply]; exact Finsupp.mem_support_iff.mp hβs)
          have hne2 : β ≠ Finsupp.single v 1 + δ := by
            intro h
            have hlt : δ v < (Finsupp.single v 1 + δ : Option (Fin n) →₀ ℕ) v := by simp
            have hge := hβle v
            rw [h] at hge
            omega
          simp only [hne2, ↓reduceIte, add_zero, add_right_inj]
          split_ifs with h
          · subst h; rfl
          · rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (opToFinsupp k n P).support δ]
        split_ifs with hδ
        · exact htop
        · rw [← htop, ← opToFinsupp_apply, Finsupp.notMem_support_iff.mp hδ]
    have hpow : ∀ t : ℕ,
        (∀ α, opCoeff k n (opD k n v ^ t * (opDPow k n γ * opC k n a)) α ≠ 0 →
          α ≤ Finsupp.single v t + γ) ∧
        opCoeff k n (opD k n v ^ t * (opDPow k n γ * opC k n a)) (Finsupp.single v t + γ) = a := by
      intro t
      induction t with
      | zero => simpa using ih a
      | succ t iht =>
        have h := hstep (Finsupp.single v t + γ) _ a iht.1 iht.2
        have hadd : Finsupp.single v 1 + (Finsupp.single v t + γ) =
            Finsupp.single v (t + 1) + γ := by
          rw [← add_assoc, ← Finsupp.single_add, Nat.add_comm 1 t]
        rw [pow_succ', mul_assoc]
        rwa [hadd] at h
    have hres := hpow m
    rw [← mul_assoc, ← opDPow_single, ← opDPow_add] at hres
    exact hres

/-- `DiffOpRing k n` has no zero divisors in characteristic zero. -/
instance instNoZeroDivisorsDiffOpRing : NoZeroDivisors (DiffOpRing k n) where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} hPQ := by
    classical
    by_contra hne
    push Not at hne
    rcases hne with ⟨hP, hQ⟩
    have hPs : (opToFinsupp k n P).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      apply hP
      rw [op_eq_sum_opCoeff k n P, h0, Finsupp.sum_zero_index]
    have hQs : (opToFinsupp k n Q).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      apply hQ
      rw [op_eq_sum_opCoeff k n Q, h0, Finsupp.sum_zero_index]
    let enc : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := Option.elim' 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun v ↦ by cases v <;> rfl
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    let key (β : Option (Fin n) →₀ ℕ) : Lex (Fin (n + 1) →₀ ℕ) := toLex (β.equivMapDomain enc)
    obtain ⟨β₁, hβ₁s, hβ₁max⟩ := Finset.exists_max_image (opToFinsupp k n P).support key hPs
    obtain ⟨β₂, hβ₂s, hβ₂max⟩ := Finset.exists_max_image (opToFinsupp k n Q).support key hQs
    have hcoeff_mul : opCoeff k n (P * Q) (β₁ + β₂) = opCoeff k n P β₁ * opCoeff k n Q β₂ := by
      have hexp : P * Q =
          ∑ γ₁ ∈ (opToFinsupp k n P).support, ∑ γ₂ ∈ (opToFinsupp k n Q).support,
            opC k n (opCoeff k n P γ₁) * (opDPow k n γ₁ * opC k n (opCoeff k n Q γ₂)) *
              opDPow k n γ₂ := by
        conv_lhs => rw [op_eq_sum_opCoeff k n P, op_eq_sum_opCoeff k n Q]
        rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
        rw [opToFinsupp_apply, opToFinsupp_apply]
        simp only [mul_assoc]
      have hlin : ∀ (s : Finset (Option (Fin n) →₀ ℕ))
          (f : (Option (Fin n) →₀ ℕ) → DiffOpRing k n) (α : Option (Fin n) →₀ ℕ),
          opCoeff k n (∑ i ∈ s, f i) α = ∑ i ∈ s, opCoeff k n (f i) α := by
        intro s f α
        induction s using Finset.induction with
        | empty => simp
        | insert x s hx ihs => rw [Finset.sum_insert hx, opCoeff_add, ihs, Finset.sum_insert hx]
      have hright_DPow : ∀ (R : DiffOpRing k n) (γ₂ α : Option (Fin n) →₀ ℕ),
          opCoeff k n (R * opDPow k n γ₂) α =
            if γ₂ ≤ α then opCoeff k n R (α - γ₂) else 0 := by
        intro R γ₂ α
        conv_lhs => rw [op_eq_sum_opCoeff k n R]
        rw [Finsupp.sum, Finset.sum_mul, hlin]
        have hterm : ∀ δ ∈ (opToFinsupp k n R).support,
            opCoeff k n (opC k n (opToFinsupp k n R δ) * opDPow k n δ * opDPow k n γ₂) α =
              if δ + γ₂ = α then opToFinsupp k n R δ else 0 := by
          intro δ _
          rw [mul_assoc, ← opDPow_add, opCoeff_opC_mul_opDPow]
        rw [Finset.sum_congr rfl hterm]
        by_cases hle : γ₂ ≤ α
        · simp only [hle, ↓reduceIte]
          have hterm' : ∀ δ ∈ (opToFinsupp k n R).support,
              (if δ + γ₂ = α then opToFinsupp k n R δ else 0) =
                if δ = α - γ₂ then opToFinsupp k n R δ else 0 := by
            intro δ _
            have hiff : δ + γ₂ = α ↔ δ = α - γ₂ := by
              constructor
              · intro h; ext v; have := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f v) h
                simp only [Finsupp.add_apply] at this
                simp only [Finsupp.tsub_apply]; omega
              · intro h; ext v; have := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f v) h
                simp only [Finsupp.tsub_apply] at this
                have hv := hle v
                simp only [Finsupp.add_apply]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm', Finset.sum_ite_eq' (opToFinsupp k n R).support (α - γ₂)]
          split_ifs with hmem
          · rw [opToFinsupp_apply]
          · rw [← opToFinsupp_apply, Finsupp.notMem_support_iff.mp hmem]
        · simp only [hle, ↓reduceIte]
          refine Finset.sum_eq_zero fun δ _ ↦ ?_
          have hne' : δ + γ₂ ≠ α := fun h ↦ hle (h ▸ le_add_self)
          simp [hne']
      rw [hexp, hlin]
      have hterm1 : ∀ γ₁ ∈ (opToFinsupp k n P).support,
          opCoeff k n (∑ γ₂ ∈ (opToFinsupp k n Q).support,
            opC k n (opCoeff k n P γ₁) * (opDPow k n γ₁ * opC k n (opCoeff k n Q γ₂)) *
              opDPow k n γ₂) (β₁ + β₂) =
            if γ₁ = β₁ then opCoeff k n P β₁ * opCoeff k n Q β₂ else 0 := by
        intro γ₁ hγ₁s
        rw [hlin]
        have hterm2 : ∀ γ₂ ∈ (opToFinsupp k n Q).support,
            opCoeff k n (opC k n (opCoeff k n P γ₁) *
              (opDPow k n γ₁ * opC k n (opCoeff k n Q γ₂)) * opDPow k n γ₂) (β₁ + β₂) =
              if γ₁ = β₁ ∧ γ₂ = β₂ then opCoeff k n P β₁ * opCoeff k n Q β₂ else 0 := by
          intro γ₂ hγ₂s
          rw [hright_DPow]
          by_cases hle2 : γ₂ ≤ β₁ + β₂
          · simp only [hle2, ↓reduceIte, opCoeff_opC_mul]
            by_cases heq : γ₁ = β₁ ∧ γ₂ = β₂
            · rcases heq with ⟨rfl, rfl⟩
              have hsub : γ₁ + γ₂ - γ₂ = γ₁ := add_tsub_cancel_right γ₁ γ₂
              rw [hsub, (opCoeff_opDPow_mul_opC_le k n γ₁ _).2]
              simp
            · simp only [heq, ↓reduceIte]
              have hzero : opCoeff k n (opDPow k n γ₁ * opC k n (opCoeff k n Q γ₂))
                  (β₁ + β₂ - γ₂) = 0 := by
                by_contra hnz
                have hle1 : β₁ + β₂ - γ₂ ≤ γ₁ :=
                  (opCoeff_opDPow_mul_opC_le k n γ₁ _).1 _ hnz
                have hsum_le : β₁ + β₂ ≤ γ₁ + γ₂ := by
                  intro v
                  have h1 := hle1 v
                  have h2 := hle2 v
                  simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1 h2 ⊢
                  omega
                have hlex_le : key (β₁ + β₂) ≤ key (γ₁ + γ₂) := by
                  have hsum_enc : (β₁ + β₂).equivMapDomain enc ≤ (γ₁ + γ₂).equivMapDomain enc := by
                    intro i
                    simpa [Finsupp.equivMapDomain_apply] using hsum_le (enc.symm i)
                  exact Finsupp.toLex_monotone hsum_enc
                have h1 : key γ₁ ≤ key β₁ := hβ₁max γ₁ hγ₁s
                have h2 : key γ₂ ≤ key β₂ := hβ₂max γ₂ hγ₂s
                have hkey_add : ∀ a b, key (a + b) = key a + key b := fun a b ↦ by
                  change toLex ((a + b).equivMapDomain enc) =
                    toLex (a.equivMapDomain enc + b.equivMapDomain enc)
                  refine congrArg toLex ?_
                  ext i
                  simp [Finsupp.equivMapDomain_apply]
                have hkey_inj : ∀ a b, key a = key b → a = b := by
                  intro a b h
                  have h' := congrArg ofLex h
                  ext v
                  have hv := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f (enc v)) h'
                  simpa [key, Finsupp.equivMapDomain_apply] using hv
                have hstrict : key (γ₁ + γ₂) < key (β₁ + β₂) := by
                  rw [hkey_add, hkey_add]
                  by_cases h1eq : key γ₁ = key β₁
                  · have hγ₁ : γ₁ = β₁ := hkey_inj γ₁ β₁ h1eq
                    have h2ne : key γ₂ ≠ key β₂ := fun h2eq ↦
                      heq ⟨hγ₁, hkey_inj γ₂ β₂ h2eq⟩
                    exact add_lt_add_of_le_of_lt h1 (lt_of_le_of_ne h2 h2ne)
                  · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne h1 h1eq) h2
                exact not_lt_of_ge hlex_le hstrict
              rw [hzero, mul_zero]
          · have hne' : ¬ (γ₁ = β₁ ∧ γ₂ = β₂) := by
              rintro ⟨rfl, rfl⟩; exact hle2 le_add_self
            simp [hle2, hne']
        rw [Finset.sum_congr rfl hterm2]
        by_cases h1 : γ₁ = β₁
        · subst h1
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_ite_eq' (opToFinsupp k n Q).support β₂]
          simp [hβ₂s]
        · simp [h1]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_ite_eq' (opToFinsupp k n P).support β₁]
      simp [hβ₁s]
    have hPne : opCoeff k n P β₁ ≠ 0 := by
      rw [← opToFinsupp_apply]; exact Finsupp.mem_support_iff.mp hβ₁s
    have hQne : opCoeff k n Q β₂ ≠ 0 := by
      rw [← opToFinsupp_apply]; exact Finsupp.mem_support_iff.mp hβ₂s
    have h0 := congrArg (fun R ↦ opCoeff k n R (β₁ + β₂)) hPQ
    rw [hcoeff_mul, opCoeff_zero] at h0
    exact mul_ne_zero hPne hQne h0

end NormalFormCharZero

section ActionOnExtension

variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- Iterated partial derivation `∂^β` on a differential extension `U`. -/
def iterDeriv (β : Option (Fin n) →₀ ℕ) (f : U) : U :=
  (List.finRange n).foldl
    (fun acc i ↦ (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc)
    ((DiffExtension.deriv (k := k) (n := n) (U := U) none)^[β none] f)

theorem iterDeriv_zero (f : U) : iterDeriv k n U 0 f = f := by
  unfold iterDeriv
  simp only [Finsupp.coe_zero, Pi.zero_apply, Function.iterate_zero_apply]
  have hfold : ∀ (l : List (Fin n)) (u : U),
      l.foldl (fun acc _ ↦ acc) u = u := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ l ih => intro u; exact ih u
  exact hfold (List.finRange n) f

private lemma deriv_iter_add (v : Option (Fin n)) (m : ℕ) (f g : U) :
    (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] (f + g) =
      (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] f +
        (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma deriv_iter_zero (v : Option (Fin n)) (m : ℕ) :
    (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] (0 : U) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma deriv_iter_comm (u v : Option (Fin n)) (m : ℕ) (f : U) :
    DiffExtension.deriv (k := k) (n := n) (U := U) u
      ((DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] f) =
    (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m]
      (DiffExtension.deriv (k := k) (n := n) (U := U) u f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', DiffExtension.deriv_comm, ih, Function.iterate_succ_apply']

theorem iterDeriv_add_arg (β : Option (Fin n) →₀ ℕ) (f g : U) :
    iterDeriv k n U β (f + g) = iterDeriv k n U β f + iterDeriv k n U β g := by
  unfold iterDeriv
  rw [deriv_iter_add k n U none (β none) f g]
  have hfold : ∀ (l : List (Fin n)) (a b : U),
      l.foldl (fun acc i ↦
          (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc) (a + b) =
        l.foldl (fun acc i ↦
            (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc) a +
          l.foldl (fun acc i ↦
            (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc) b := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i l ih =>
      intro a b
      simp only [List.foldl_cons]
      rw [deriv_iter_add k n U (some i) (β (some i)) a b]
      exact ih _ _
  exact hfold (List.finRange n) _ _

theorem iterDeriv_zero_arg (β : Option (Fin n) →₀ ℕ) :
    iterDeriv k n U β 0 = 0 := by
  unfold iterDeriv
  rw [deriv_iter_zero k n U none (β none)]
  have hfold : ∀ (l : List (Fin n)),
      l.foldl (fun acc i ↦
        (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc)
        (0 : U) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [deriv_iter_zero k n U (some i) (β (some i))]
      exact ih
  exact hfold (List.finRange n)

/-- Applying `DiffExtension.deriv v` increments the `v`-component of `iterDeriv`. -/
theorem deriv_iterDeriv (v : Option (Fin n)) (β : Option (Fin n) →₀ ℕ) (f : U) :
    DiffExtension.deriv (k := k) (n := n) (U := U) v (iterDeriv k n U β f) =
      iterDeriv k n U (Finsupp.single v 1 + β) f := by
  unfold iterDeriv
  cases v with
  | none =>
    have hcomm_fold : ∀ (l : List (Fin n)) (u : U),
        DiffExtension.deriv (k := k) (n := n) (U := U) none
          (l.foldl (fun acc i ↦
            (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc) u) =
          l.foldl (fun acc i ↦
            (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc)
            (DiffExtension.deriv (k := k) (n := n) (U := U) none u) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons i l ih =>
        intro u
        simp only [List.foldl_cons]
        rw [ih, deriv_iter_comm k n U none (some i) (β (some i)) u]
    rw [hcomm_fold,
      ← Function.iterate_succ_apply' (DiffExtension.deriv (k := k) (n := n) (U := U) none) (β none)]
    have harg : (Finsupp.single (none : Option (Fin n)) 1 + β : Option (Fin n) →₀ ℕ) none =
        β none + 1 := by
      simp [Nat.add_comm]
    rw [harg]
    have hfun : (fun (acc : U) (i : Fin n) ↦
        (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[
          (Finsupp.single (none : Option (Fin n)) 1 + β : Option (Fin n) →₀ ℕ) (some i)] acc) =
      (fun (acc : U) (i : Fin n) ↦
        (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc) := by
      funext acc i
      simp
    rw [hfun]
  | some j =>
    let β' : Option (Fin n) →₀ ℕ := Finsupp.single (some j : Option (Fin n)) 1 + β
    have hfold_step : ∀ (l : List (Fin n)) (u : U),
        l.Nodup → j ∈ l →
        DiffExtension.deriv (k := k) (n := n) (U := U) (some j)
          (l.foldl (fun acc i ↦
            (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β (some i)] acc) u) =
          l.foldl (fun acc i ↦
            (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β' (some i)] acc) u := by
      intro l; induction l with
      | nil => intro _ _ h; simp at h
      | cons i l ih =>
        intro u hnodup hj
        rw [List.nodup_cons] at hnodup
        simp only [List.foldl_cons]
        by_cases hij : i = j
        · subst hij
          have hcomm_tail : ∀ (l' : List (Fin n)) (w : U), i ∉ l' →
              DiffExtension.deriv (k := k) (n := n) (U := U) (some i)
                (l'.foldl (fun acc r ↦
                  (DiffExtension.deriv (k := k) (n := n) (U := U) (some r))^[β (some r)] acc) w) =
                l'.foldl (fun acc r ↦
                  (DiffExtension.deriv (k := k) (n := n) (U := U) (some r))^[β' (some r)] acc)
                  (DiffExtension.deriv (k := k) (n := n) (U := U) (some i) w) := by
            intro l'; induction l' with
            | nil => intro _ _; rfl
            | cons r l'' ihl'' =>
              intro w hni
              have hir : i ≠ r := fun h ↦ hni (h ▸ List.mem_cons_self ..)
              have hni'' : i ∉ l'' := fun h ↦ hni (List.mem_cons_of_mem r h)
              simp only [List.foldl_cons]
              rw [ihl'' _ hni'', deriv_iter_comm k n U (some i) (some r) (β (some r)) w]
              have hr : β' (some r) = β (some r) := by
                simp [β', Ne.symm hir]
              rw [hr]
          rw [hcomm_tail l _ hnodup.1,
            ← Function.iterate_succ_apply'
              (DiffExtension.deriv (k := k) (n := n) (U := U) (some i)) (β (some i))]
          have hi_val : β' (some i) = β (some i) + 1 := by
            simp [β', Nat.add_comm]
          rw [hi_val]
        · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
          rw [ih _ hnodup.2 hjl]
          have hi_val : β' (some i) = β (some i) := by
            simp [β', hij]
          rw [hi_val]
    have hnone : β' none = β none := by simp [β']
    change DiffExtension.deriv (k := k) (n := n) (U := U) (some j) _ =
      (List.finRange n).foldl (fun acc i ↦
        (DiffExtension.deriv (k := k) (n := n) (U := U) (some i))^[β' (some i)] acc)
        ((DiffExtension.deriv (k := k) (n := n) (U := U) none)^[β' none] f)
    rw [hnone]
    exact hfold_step (List.finRange n) _ (List.nodup_finRange n) (List.mem_finRange j)

variable [CharZero k]

/-- Canonical action of a differential operator `P ∈ 𝔇 = K⟨∂_t, ∂_x⟩` on an element `f ∈ U`. -/
def opApply (P : DiffOpRing k n) (f : U) : U :=
  (opToFinsupp k n P).sum fun β a ↦ algebraMap (ParamRatFunc k n) U a * iterDeriv k n U β f

theorem opApply_eq_sum (c : (Option (Fin n) →₀ ℕ) →₀ ParamRatFunc k n) (f : U) :
    opApply k n U (c.sum fun β a ↦ opC k n a * opDPow k n β) f =
      c.sum fun β a ↦ algebraMap (ParamRatFunc k n) U a * iterDeriv k n U β f := by
  have hf : opToFinsupp k n (c.sum fun β a ↦ opC k n a * opDPow k n β) = c := by
    ext α
    rw [opToFinsupp_apply, opCoeff_sum]
  unfold opApply
  rw [hf]

@[simp]
theorem opApply_zero (f : U) : opApply k n U 0 f = 0 := by
  have h := opApply_eq_sum k n U 0 f
  simpa using h

@[simp]
theorem opApply_one (f : U) : opApply k n U 1 f = f := by
  have h := opApply_eq_sum k n U (Finsupp.single 0 1) f
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simpa [opDPow_zero, iterDeriv_zero] using h

@[simp]
theorem opApply_opC (a : ParamRatFunc k n) (f : U) :
    opApply k n U (opC k n a) f = algebraMap (ParamRatFunc k n) U a * f := by
  have h := opApply_eq_sum k n U (Finsupp.single 0 a) f
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simpa [opDPow_zero, iterDeriv_zero] using h

@[simp]
theorem opApply_opD (v : Option (Fin n)) (f : U) :
    opApply k n U (opD k n v) f = DiffExtension.deriv (k := k) (n := n) (U := U) v f := by
  have h := opApply_eq_sum k n U (Finsupp.single (Finsupp.single v 1) 1) f
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [opC_one, opDPow_single, pow_one, one_mul, map_one] at h
  rw [h]
  have h1 := deriv_iterDeriv k n U v 0 f
  rw [iterDeriv_zero, add_zero] at h1
  exact h1.symm

@[simp]
theorem opApply_opDPow (β : Option (Fin n) →₀ ℕ) (f : U) :
    opApply k n U (opDPow k n β) f = iterDeriv k n U β f := by
  have h := opApply_eq_sum k n U (Finsupp.single β 1) f
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simpa using h

theorem opApply_add_left (P Q : DiffOpRing k n) (f : U) :
    opApply k n U (P + Q) f = opApply k n U P f + opApply k n U Q f := by
  classical
  have h1 : opToFinsupp k n (P + Q) = opToFinsupp k n P + opToFinsupp k n Q := by
    ext α; simp [opToFinsupp_apply]
  unfold opApply
  rw [h1, Finsupp.sum_add_index']
  · intro β; simp
  · intro β a b; rw [map_add, add_mul]

omit [CharZero k] in
theorem opApply_add_right (P : DiffOpRing k n) (f g : U) :
    opApply k n U P (f + g) = opApply k n U P f + opApply k n U P g := by
  unfold opApply
  simp only [Finsupp.sum, iterDeriv_add_arg, mul_add, Finset.sum_add_distrib]

omit [CharZero k] in
theorem opApply_zero_right (P : DiffOpRing k n) :
    opApply k n U P 0 = 0 := by
  unfold opApply
  simp only [Finsupp.sum, iterDeriv_zero_arg, mul_zero, Finset.sum_const_zero]

theorem opApply_smul_left (c : k) (P : DiffOpRing k n) (f : U) :
    opApply k n U (c • P) f = algebraMap k U c * opApply k n U P f := by
  classical
  have h1 : opToFinsupp k n (c • P) = c • opToFinsupp k n P := by
    ext α; simp [opToFinsupp_apply]
  unfold opApply
  rw [h1, Finsupp.sum_smul_index' (by intro β; simp)]
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k (ParamRatFunc k n) U, mul_assoc]

theorem opApply_mul (P Q : DiffOpRing k n) (f : U) :
    opApply k n U (P * Q) f = opApply k n U P (opApply k n U Q f) := by
  classical
  have hlin : ∀ (s : Finset (Option (Fin n) →₀ ℕ))
      (g : (Option (Fin n) →₀ ℕ) → DiffOpRing k n) (u : U),
      opApply k n U (∑ i ∈ s, g i) u = ∑ i ∈ s, opApply k n U (g i) u := by
    intro s g u
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ihs => rw [Finset.sum_insert hx, opApply_add_left, ihs, Finset.sum_insert hx]
  have h_opC : ∀ (a : ParamRatFunc k n) (R : DiffOpRing k n),
      opApply k n U (opC k n a * R) f = algebraMap (ParamRatFunc k n) U a * opApply k n U R f := by
    intro a R
    have hf : opToFinsupp k n (opC k n a * R) = a • opToFinsupp k n R := by
      ext α; simp [opToFinsupp_apply]
    unfold opApply
    rw [hf, Finsupp.sum_smul_index' (by intro β; simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [smul_eq_mul, map_mul, mul_assoc]
  have h_opD : ∀ (v : Option (Fin n)) (R : DiffOpRing k n),
      opApply k n U (opD k n v * R) f =
        DiffExtension.deriv (k := k) (n := n) (U := U) v (opApply k n U R f) := by
    intro v R
    conv_lhs => rw [op_eq_sum_opCoeff k n R]
    rw [Finsupp.sum, Finset.mul_sum, hlin]
    conv_rhs => unfold opApply
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← mul_assoc, opD_mul_opC, add_mul, opApply_add_left, mul_assoc, opD_mul_opDPow,
      h_opC, h_opC, opApply_opDPow, opApply_opDPow, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      DiffExtension.deriv_algebraMap, deriv_iterDeriv]
    ring
  have h_opDPow : ∀ (γ : Option (Fin n) →₀ ℕ) (R : DiffOpRing k n),
      opApply k n U (opDPow k n γ * R) f = iterDeriv k n U γ (opApply k n U R f) := by
    intro γ
    induction γ using Finsupp.induction with
    | zero => intro R; simp [opDPow_zero, iterDeriv_zero]
    | single_add v m γ hv hm ih =>
      intro R
      have hpow : ∀ (t : ℕ) (S : DiffOpRing k n),
          opApply k n U (opD k n v ^ t * S) f =
            (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[t] (opApply k n U S f) := by
        intro t
        induction t with
        | zero => intro S; simp
        | succ t iht =>
          intro S
          rw [pow_succ', mul_assoc, h_opD, iht, Function.iterate_succ_apply']
      rw [opDPow_add, opDPow_single, mul_assoc, hpow, ih]
      have hiter : ∀ (t : ℕ) (δ : Option (Fin n) →₀ ℕ) (u : U),
          (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[t] (iterDeriv k n U δ u) =
            iterDeriv k n U (Finsupp.single v t + δ) u := by
        intro t
        induction t with
        | zero => intro δ u; simp
        | succ t iht =>
          intro δ u
          rw [Function.iterate_succ_apply', iht, deriv_iterDeriv, ← add_assoc,
            ← Finsupp.single_add, Nat.add_comm 1 t]
      exact hiter m γ (opApply k n U R f)
  conv_lhs => rw [op_eq_sum_opCoeff k n P]
  rw [Finsupp.sum, Finset.sum_mul, hlin]
  conv_rhs => unfold opApply
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_assoc, h_opC, h_opDPow]
  rfl

theorem opApply_sub_left (P Q : DiffOpRing k n) (f : U) :
    opApply k n U (P - Q) f = opApply k n U P f - opApply k n U Q f := by
  have h := opApply_add_left k n U (P - Q) Q f
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem opApply_neg_left (P : DiffOpRing k n) (f : U) :
    opApply k n U (-P) f = -opApply k n U P f := by
  simpa using opApply_sub_left k n U 0 P f

theorem opApply_sum_left {ι : Type*} (s : Finset ι) (P : ι → DiffOpRing k n) (f : U) :
    opApply k n U (∑ i ∈ s, P i) f = ∑ i ∈ s, opApply k n U (P i) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, opApply_add_left, ih, Finset.sum_insert ha]

omit [CharZero k] in
theorem opApply_sub_right (P : DiffOpRing k n) (f g : U) :
    opApply k n U P (f - g) = opApply k n U P f - opApply k n U P g := by
  have h := opApply_add_right k n U P (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [CharZero k] in
theorem opApply_neg_right (P : DiffOpRing k n) (f : U) :
    opApply k n U P (-f) = -opApply k n U P f := by
  simpa [opApply_zero_right] using opApply_sub_right k n U P 0 f

theorem opApply_pow_opD (v : Option (Fin n)) (m : ℕ) (f : U) :
    opApply k n U (opD k n v ^ m) f =
      (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', opApply_mul, opApply_opD, ih, Function.iterate_succ_apply']

end ActionOnExtension

end DiffOpConstruction

end Papers.arxiv_2101_06576
