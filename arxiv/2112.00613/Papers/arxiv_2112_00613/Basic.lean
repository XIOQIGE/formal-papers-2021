module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Polynomial in Non-Commutative
   Algebra", arXiv:2112.00613 (v1), https://arxiv.org/abs/2112.00613. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Tensor Polynomials over Associative Algebras

Foundational definitions and structural theorems for polynomials represented by tensor powers over
an associative algebra, following Sections 1–3 of Aleks Kleyn, *Polynomial in Non-Commutative
Algebra* (`arXiv:2112.00613v1`).

## Main declarations

- `interleaveProd`: interleaved product `c₀ * x₀ * c₁ * ... * x_{n-1} * cₙ` in a ring `A`.
- `tensorEvalMulti`: the canonical `R`-linear map
  `(⨂[R]^(n + 1) A) →ₗ[R] MultilinearMap R (fun _ : Fin n ↦ A) A`.
- `tensorPermAction`: representation of `(⨂[R]^(n + 1) A) × Equiv.Perm (Fin n)` acting on tuples of
  `R`-endomorphisms `Fin n → Module.End R A`.
- `tensorEvalHomog`: evaluation of a tensor in `⨂[R]^(n + 1) A` as a homogeneous polynomial map
  `A → A`.
- `IsHomogeneousPoly` and `HomogeneousPoly`: the `R`-submodule (and abelian group) of homogeneous
  polynomials of degree `n` on an `R`-module `A`.
- `monomial`, `monomial_zero`, `monomial_succ`: monomials of degree `k` and their recursive
  factorization `p_k(x) = p_{k-1}(x) * x * a_k`.
- `TensorPoly`, `evalTensorPoly`: the direct sum `⨁ n : ℕ, ⨂[R]^(n + 1) A` of tensor polynomials
  and its evaluation map `A → A`.
- `tensorPolyMul`, `tensorEvalHomog_tensorPolyMul`, `mulTensorPoly`, `evalTensorPoly_mul`: the
  bilinear contraction product `* : (⨂[R]^(n + 1) A) × (⨂[R]^(m + 1) A) → ⨂[R]^(n + m + 1) A` and
  its compatibility `(a * b) ∘ x^{n+m} = (a ∘ x^n)(b ∘ x^m)`.
- `tensorOneEquiv`, `tensorTwoEquiv`, `tensorSplitLast`: canonical linear equivalences relating
  low tensor powers and inductive splitting `⨂[R]^(n + 2) A ≃ₗ[R] (⨂[R]^(n + 1) A) ⊗[R] A`.

## Source correspondence

- `Preface.Monomial.English.tex` (`\section{Linear Map}`, `\section{Polynomial}`,
  `\section{Operations with Polynomials}`) and `Stmt.Module.English.tex` (`monomial of power k`,
  `polynomial*polynomial`, `(a*b)x=(ax)(bx)`), `arXiv:2112.00613v1` (in `Stmt.Module.Eq.tex`,
  `polynomial*polynomial, 1` prints `b_n` in place of `b_m`; the intended bilinear map
  `A^{n⊗} × A^{m⊗} → A^{(n+m-1)⊗}` is implemented verbatim).
-/

public section

namespace Papers.arxiv_2112_00613

open scoped TensorProduct DirectSum

/-! ### Interleaved products -/

section InterleaveProd

variable {A : Type*} [Ring A]

/-- The interleaved product `c 0 * x 0 * c 1 * ... * x (n - 1) * c n` in a ring `A`, defined
recursively by `interleaveProd 0 c x = c 0` and
`interleaveProd (n + 1) c x = interleaveProd n c.init x.init * x (last n) * c (last (n + 1))`. -/
def interleaveProd : ∀ (n : ℕ), (Fin (n + 1) → A) → (Fin n → A) → A
  | 0, c, _ => c 0
  | n + 1, c, x =>
    interleaveProd n (Fin.init c) (Fin.init x) * x (Fin.last n) * c (Fin.last (n + 1))

@[simp]
theorem interleaveProd_zero (c : Fin 1 → A) (x : Fin 0 → A) :
    interleaveProd 0 c x = c 0 := by rfl

@[simp]
theorem interleaveProd_succ (n : ℕ) (c : Fin (n + 2) → A) (x : Fin (n + 1) → A) :
    interleaveProd (n + 1) c x =
      interleaveProd n (Fin.init c) (Fin.init x) * x (Fin.last n) * c (Fin.last (n + 1)) := by rfl

theorem interleaveProd_one (c : Fin 2 → A) (x : Fin 1 → A) :
    interleaveProd 1 c x = c 0 * x 0 * c 1 := by rfl

theorem interleaveProd_add_left : ∀ (n : ℕ) (c : Fin (n + 1) → A) (x : Fin n → A)
    (i : Fin (n + 1)) (u v : A),
    interleaveProd n (Function.update c i (u + v)) x =
      interleaveProd n (Function.update c i u) x + interleaveProd n (Function.update c i v) x
  | 0, c, x, i, u, v => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [interleaveProd]
  | n + 1, c, x, i, u, v => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [interleaveProd_succ, Function.update_self]
        have hinit : ∀ w : A, Fin.init (Function.update c (Fin.last (n + 1)) w) = Fin.init c := by
          intro w; ext k
          simp [Fin.init]
        rw [hinit (u + v), hinit u, hinit v, mul_add]
      · simp only [interleaveProd_succ,
          Function.update_of_ne (Fin.castSucc_ne_last j).symm]
        have hinit : ∀ w : A, Fin.init (Function.update c j.castSucc w) =
            Function.update (Fin.init c) j w := by
          intro w; ext k
          by_cases hk : k = j
          · subst hk; simp [Fin.init]
          · have hk' : k.castSucc ≠ j.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
            simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne hk']
        rw [hinit (u + v), hinit u, hinit v, interleaveProd_add_left n (Fin.init c) (Fin.init x) j,
          add_mul, add_mul]

theorem interleaveProd_smul_left {R : Type*} [CommRing R] [Algebra R A] :
    ∀ (n : ℕ) (c : Fin (n + 1) → A) (x : Fin n → A) (i : Fin (n + 1)) (r : R) (u : A),
    interleaveProd n (Function.update c i (r • u)) x =
      r • interleaveProd n (Function.update c i u) x
  | 0, c, x, i, r, u => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [interleaveProd]
  | n + 1, c, x, i, r, u => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [interleaveProd_succ, Function.update_self]
        have hinit : ∀ w : A, Fin.init (Function.update c (Fin.last (n + 1)) w) = Fin.init c := by
          intro w; ext k
          simp [Fin.init]
        rw [hinit (r • u), hinit u, mul_smul_comm]
      · simp only [interleaveProd_succ,
          Function.update_of_ne (Fin.castSucc_ne_last j).symm]
        have hinit : ∀ w : A, Fin.init (Function.update c j.castSucc w) =
            Function.update (Fin.init c) j w := by
          intro w; ext k
          by_cases hk : k = j
          · subst hk; simp [Fin.init]
          · have hk' : k.castSucc ≠ j.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
            simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne hk']
        rw [hinit (r • u), hinit u, interleaveProd_smul_left n (Fin.init c) (Fin.init x) j,
          smul_mul_assoc, smul_mul_assoc]

theorem interleaveProd_add_right : ∀ (n : ℕ) (c : Fin (n + 1) → A) (x : Fin n → A)
    (i : Fin n) (u v : A),
    interleaveProd n c (Function.update x i (u + v)) =
      interleaveProd n c (Function.update x i u) + interleaveProd n c (Function.update x i v)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | n + 1, c, x, i, u, v => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [interleaveProd_succ, Function.update_self]
        have hinit : ∀ w : A, Fin.init (Function.update x (Fin.last n) w) = Fin.init x := by
          intro w; ext k
          simp [Fin.init]
        rw [hinit (u + v), hinit u, hinit v, mul_add, add_mul]
      · simp only [interleaveProd_succ,
          Function.update_of_ne (Fin.castSucc_ne_last j).symm]
        have hinit : ∀ w : A, Fin.init (Function.update x j.castSucc w) =
            Function.update (Fin.init x) j w := by
          intro w; ext k
          by_cases hk : k = j
          · subst hk; simp [Fin.init]
          · have hk' : k.castSucc ≠ j.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
            simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne hk']
        rw [hinit (u + v), hinit u, hinit v, interleaveProd_add_right n (Fin.init c) (Fin.init x) j,
          add_mul, add_mul]

theorem interleaveProd_smul_right {R : Type*} [CommRing R] [Algebra R A] :
    ∀ (n : ℕ) (c : Fin (n + 1) → A) (x : Fin n → A) (i : Fin n) (r : R) (u : A),
    interleaveProd n c (Function.update x i (r • u)) =
      r • interleaveProd n c (Function.update x i u)
  | 0, _, _, i, _, _ => Fin.elim0 i
  | n + 1, c, x, i, r, u => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [interleaveProd_succ, Function.update_self]
        have hinit : ∀ w : A, Fin.init (Function.update x (Fin.last n) w) = Fin.init x := by
          intro w; ext k
          simp [Fin.init]
        rw [hinit (r • u), hinit u, mul_smul_comm, smul_mul_assoc]
      · simp only [interleaveProd_succ,
          Function.update_of_ne (Fin.castSucc_ne_last j).symm]
        have hinit : ∀ w : A, Fin.init (Function.update x j.castSucc w) =
            Function.update (Fin.init x) j w := by
          intro w; ext k
          by_cases hk : k = j
          · subst hk; simp [Fin.init]
          · have hk' : k.castSucc ≠ j.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
            simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne hk']
        rw [hinit (r • u), hinit u, interleaveProd_smul_right n (Fin.init c) (Fin.init x) j,
          smul_mul_assoc, smul_mul_assoc]

end InterleaveProd

/-! ### Tensor Evaluation as Multilinear Maps and Homogeneous Polynomials -/

section TensorEvaluation

variable (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- For fixed coefficient tuple `c : Fin (n + 1) → A`, the `n`-multilinear map sending
`x : Fin n → A` to `c 0 * x 0 * c 1 * ... * x (n - 1) * c n`. -/
def interleaveMultilinear (n : ℕ) (c : Fin (n + 1) → A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A where
  toFun := interleaveProd n c
  map_update_add' := by
    intro inst x i u v
    have h : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst h
    exact interleaveProd_add_right n c x i u v
  map_update_smul' := by
    intro inst x i r u
    have h : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst h
    exact interleaveProd_smul_right (R := R) n c x i r u

@[simp]
theorem interleaveMultilinear_apply (n : ℕ) (c : Fin (n + 1) → A) (x : Fin n → A) :
    interleaveMultilinear R A n c x = interleaveProd n c x := by rfl

private def interleaveMultilinearCoeffs (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) where
  toFun := interleaveMultilinear R A n
  map_update_add' := by
    intro inst c i u v
    have h : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
    subst h
    ext x
    exact interleaveProd_add_left n c x i u v
  map_update_smul' := by
    intro inst c i r u
    have h : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
    subst h
    ext x
    exact interleaveProd_smul_left (R := R) n c x i r u

/-- The canonical `R`-linear map `(⨂[R]^(n + 1) A) →ₗ[R] MultilinearMap R (fun _ : Fin n ↦ A) A`
mapping a pure tensor `a₀ ⊗ ... ⊗ aₙ` to
`(x₀, ..., x_{n-1}) ↦ a₀ * x₀ * a₁ * ... * x_{n-1} * aₙ`. -/
noncomputable def tensorEvalMulti (n : ℕ) :
    (⨂[R]^(n + 1) A) →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A :=
  PiTensorProduct.lift (interleaveMultilinearCoeffs R A n)

@[simp]
theorem tensorEvalMulti_tprod (n : ℕ) (c : Fin (n + 1) → A) (x : Fin n → A) :
    tensorEvalMulti R A n (PiTensorProduct.tprod R c) x = interleaveProd n c x := by
  simp [tensorEvalMulti, PiTensorProduct.lift.tprod, interleaveMultilinearCoeffs]

theorem tensorEvalMulti_tprod_eq (n : ℕ) (c : Fin (n + 1) → A) :
    tensorEvalMulti R A n (PiTensorProduct.tprod R c) = interleaveMultilinear R A n c := by
  ext x
  exact tensorEvalMulti_tprod R A n c x

/-- The action of a tensor `d ∈ ⨂[R]^(n + 1) A` and a permutation `σ ∈ Equiv.Perm (Fin n)` on a
tuple of linear maps `f : Fin n → Module.End R A`, sending `(x₀, ..., x_{n-1})` to
`(tensorEvalMulti d) (f (σ 0) (x (σ 0)), ..., f (σ (n - 1)) (x (σ (n - 1))))`. -/
noncomputable def tensorPermAction (n : ℕ) (d : ⨂[R]^(n + 1) A) (σ : Equiv.Perm (Fin n))
    (f : Fin n → Module.End R A) : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A :=
  ((tensorEvalMulti R A n d).compLinearMap (fun i ↦ f (σ i))).domDomCongr σ

@[simp]
theorem tensorPermAction_apply (n : ℕ) (d : ⨂[R]^(n + 1) A) (σ : Equiv.Perm (Fin n))
    (f : Fin n → Module.End R A) (x : Fin n → A) :
    tensorPermAction R A n d σ f x =
      tensorEvalMulti R A n d (fun i ↦ f (σ i) (x (σ i))) := by
  simp [tensorPermAction, MultilinearMap.domDomCongr_apply]

theorem tensorPermAction_id (n : ℕ) (d : ⨂[R]^(n + 1) A) :
    tensorPermAction R A n d 1 (fun _ ↦ LinearMap.id) = tensorEvalMulti R A n d := by
  ext x
  simp [tensorPermAction_apply]

/-- Evaluation of a tensor `p ∈ ⨂[R]^(n + 1) A` as a homogeneous polynomial map `A → A`,
`p ∘ x^n = tensorEvalMulti R A n p (x, ..., x)`. -/
noncomputable def tensorEvalHomog (n : ℕ) : (⨂[R]^(n + 1) A) →ₗ[R] (A → A) where
  toFun p x := tensorEvalMulti R A n p (fun _ ↦ x)
  map_add' p q := by
    ext x
    simp
  map_smul' r p := by
    ext x
    simp

@[simp]
theorem tensorEvalHomog_apply (n : ℕ) (p : ⨂[R]^(n + 1) A) (x : A) :
    tensorEvalHomog R A n p x = tensorEvalMulti R A n p (fun _ ↦ x) := by rfl

theorem tensorEvalHomog_tprod (n : ℕ) (c : Fin (n + 1) → A) (x : A) :
    tensorEvalHomog R A n (PiTensorProduct.tprod R c) x = interleaveProd n c (fun _ ↦ x) := by
  simp [tensorEvalHomog_apply]

theorem tensorEvalHomog_smul_arg (n : ℕ) (p : ⨂[R]^(n + 1) A) (r : R) (x : A) :
    tensorEvalHomog R A n p (r • x) = r ^ n • tensorEvalHomog R A n p x := by
  rw [tensorEvalHomog_apply, tensorEvalHomog_apply]
  have h : (fun _ : Fin n ↦ r • x) = fun _ : Fin n ↦ r • (fun _ : Fin n ↦ x) ‹_› := rfl
  rw [h, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

end TensorEvaluation

/-! ### Homogeneous Polynomials and Monomials -/

section HomogeneousPolynomials

variable (R : Type*) (A : Type*) [CommRing R] [AddCommGroup A] [Module R A]

/-- A map `p : A → A` is a homogeneous polynomial of degree `n` over `R` if there exists an
`n`-multilinear map `f : A^n → A` such that `p x = f (x, ..., x)` for all `x ∈ A`. -/
def IsHomogeneousPoly (n : ℕ) (p : A → A) : Prop :=
  ∃ f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A, ∀ x : A, p x = f (fun _ ↦ x)

@[simp]
theorem isHomogeneousPoly_iff (n : ℕ) (p : A → A) :
    IsHomogeneousPoly R A n p ↔
      ∃ f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A,
        ∀ x : A, p x = f (fun _ ↦ x) := Iff.rfl

/-- The `R`-submodule (in particular, abelian group) `A_n[x]` of homogeneous polynomials of
degree `n` on an `R`-module `A`. -/
def homogeneousPolySubmodule (n : ℕ) : Submodule R (A → A) where
  carrier := {p | IsHomogeneousPoly R A n p}
  add_mem' := by
    rintro p q ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, fun x ↦ by simp [hf x, hg x]⟩
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro r p ⟨f, hf⟩
    exact ⟨r • f, fun x ↦ by simp [hf x]⟩

@[simp]
theorem mem_homogeneousPolySubmodule (n : ℕ) (p : A → A) :
    p ∈ homogeneousPolySubmodule R A n ↔ IsHomogeneousPoly R A n p := Iff.rfl

/-- The carrier type `A_n[x]` of homogeneous polynomials of degree `n`, equipped with its
canonical `AddCommGroup` and `Module R` structures (Section 2, first theorem). -/
abbrev HomogeneousPoly (n : ℕ) : Type _ := ↥(homogeneousPolySubmodule R A n)

theorem homogeneousPoly_smul_arg {n : ℕ} {p : A → A} (hp : IsHomogeneousPoly R A n p)
    (r : R) (x : A) : p (r • x) = r ^ n • p x := by
  rcases hp with ⟨f, hf⟩
  rw [hf (r • x), hf x]
  have h : (fun _ : Fin n ↦ r • x) = fun i : Fin n ↦ r • (fun _ : Fin n ↦ x) i := rfl
  rw [h, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

end HomogeneousPolynomials

section Monomials

variable (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A]

theorem tensorEvalHomog_isHomogeneousPoly (n : ℕ) (p : ⨂[R]^(n + 1) A) :
    IsHomogeneousPoly R A n (tensorEvalHomog R A n p) :=
  ⟨tensorEvalMulti R A n p, fun _ ↦ rfl⟩

/-- A monomial of degree `k` determined by a pure tensor `c₀ ⊗ ... ⊗ c_k ∈ ⨂[R]^(k + 1) A`. -/
noncomputable def monomial (k : ℕ) (c : Fin (k + 1) → A) : A → A :=
  tensorEvalHomog R A k (PiTensorProduct.tprod R c)

@[simp]
theorem monomial_apply (k : ℕ) (c : Fin (k + 1) → A) (x : A) :
    monomial R A k c x = interleaveProd k c (fun _ ↦ x) := by
  simp [monomial]

theorem monomial_isHomogeneousPoly (k : ℕ) (c : Fin (k + 1) → A) :
    IsHomogeneousPoly R A k (monomial R A k c) :=
  tensorEvalHomog_isHomogeneousPoly R A k (PiTensorProduct.tprod R c)

/-- Part 1 of `monomial of power k`: a monomial of power `0` is a constant `a₀ ∈ A`. -/
theorem monomial_zero (c : Fin 1 → A) (x : A) :
    monomial R A 0 c x = c 0 := by
  simp [monomial_apply]

/-- Part 2 of `monomial of power k`: any monomial of power `k + 1` factors recursively as
`p_{k+1}(x) = p_k(x) * x * a_{k+1}` where `p_k` is a monomial of power `k` and `a_{k+1} ∈ A`. -/
theorem monomial_succ (k : ℕ) (c : Fin (k + 2) → A) (x : A) :
    monomial R A (k + 1) c x = monomial R A k (Fin.init c) x * x * c (Fin.last (k + 1)) := by
  simp only [monomial_apply, interleaveProd_succ]
  rfl

end Monomials

/-! ### Low Tensor Power Equivalences and Inductive Splitting -/

section FinTupleHelpers

private theorem append_init_last {α : Type*} {n : ℕ} (c : Fin (n + 2) → α) :
    Fin.append (Fin.init c) (fun _ : Fin 1 ↦ c (Fin.last (n + 1))) = c := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.append (Fin.init c) (fun _ : Fin 1 ↦ c (Fin.last (n + 1)))
      (Fin.natAdd (n + 1) (0 : Fin 1)) = c (Fin.last (n + 1))
    rw [Fin.append_right]
  · change Fin.append (Fin.init c) (fun _ : Fin 1 ↦ c (Fin.last (n + 1)))
      (Fin.castAdd 1 j) = c j.castSucc
    rw [Fin.append_left]
    rfl

private theorem init_append_single {α : Type*} {n : ℕ} (c : Fin (n + 1) → α) (a : α) :
    Fin.init (Fin.append c (fun _ : Fin 1 ↦ a)) = c := by
  ext j
  change Fin.append c (fun _ : Fin 1 ↦ a) (Fin.castAdd 1 j) = c j
  rw [Fin.append_left]

private theorem last_append_single {α : Type*} {n : ℕ} (c : Fin (n + 1) → α) (a : α) :
    Fin.append c (fun _ : Fin 1 ↦ a) (Fin.last (n + 1)) = a := by
  change Fin.append c (fun _ : Fin 1 ↦ a) (Fin.natAdd (n + 1) (0 : Fin 1)) = a
  rw [Fin.append_right]

end FinTupleHelpers

section TensorEquivs

variable (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Canonical `R`-linear equivalence `⨂[R]^1 A ≃ₗ[R] A` identifying `tprod ![a]` with `a`. -/
noncomputable def tensorOneEquiv : (⨂[R]^1 A) ≃ₗ[R] A :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

@[simp]
theorem tensorOneEquiv_tprod (c : Fin 1 → A) :
    tensorOneEquiv R A (PiTensorProduct.tprod R c) = c 0 := by
  simp [tensorOneEquiv, PiTensorProduct.subsingletonEquiv_apply_tprod]

@[simp]
theorem tensorOneEquiv_symm_apply (a : A) :
    (tensorOneEquiv R A).symm a = PiTensorProduct.tprod R (fun _ : Fin 1 ↦ a) := by
  apply (tensorOneEquiv R A).injective
  simp

theorem tensorEvalHomog_zero (p : ⨂[R]^1 A) (x : A) :
    tensorEvalHomog R A 0 p x = tensorOneEquiv R A p := by
  refine PiTensorProduct.induction_on p ?_ ?_
  · intro r c
    simp [map_smul]
  · intro u v hu hv
    rw [map_add, Pi.add_apply, map_add, hu, hv]

private def tprodPairOp :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (A ⊗[R] Aᵐᵒᵖ) where
  toFun c := c 0 ⊗ₜ[R] MulOpposite.op (c 1)
  map_update_add' := by
    intro inst c i u v
    have h : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst h
    fin_cases i
    · simp [TensorProduct.add_tmul]
    · simp [TensorProduct.tmul_add]
  map_update_smul' := by
    intro inst c i r u
    have h : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst h
    fin_cases i
    · simp [TensorProduct.smul_tmul']
    · simp [TensorProduct.tmul_smul]

private def pairOpToTensorTwo :
    (A ⊗[R] Aᵐᵒᵖ) →ₗ[R] (⨂[R]^2 A) :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ PiTensorProduct.tprod R ![a, b.unop]
          map_add' := fun b₁ b₂ ↦ by
            have h : ![a, (b₁ + b₂).unop] =
                Function.update (![a, b₁.unop] : Fin 2 → A) 1 (b₁.unop + b₂.unop) := by
              ext k; fin_cases k <;> simp
            have h1 : (![a, b₁.unop] : Fin 2 → A) =
                Function.update (![a, b₁.unop] : Fin 2 → A) 1 b₁.unop := by
              ext k; fin_cases k <;> simp
            have h2 : (![a, b₂.unop] : Fin 2 → A) =
                Function.update (![a, b₁.unop] : Fin 2 → A) 1 b₂.unop := by
              ext k; fin_cases k <;> simp
            rw [h, (PiTensorProduct.tprod R).map_update_add, ← h1, ← h2]
          map_smul' := fun r b ↦ by
            have h : ![a, (r • b).unop] =
                Function.update (![a, b.unop] : Fin 2 → A) 1 (r • b.unop) := by
              ext k; fin_cases k <;> simp
            have h1 : (![a, b.unop] : Fin 2 → A) =
                Function.update (![a, b.unop] : Fin 2 → A) 1 b.unop := by
              ext k; fin_cases k <;> simp
            rw [h, (PiTensorProduct.tprod R).map_update_smul, ← h1] }
      map_add' := fun a₁ a₂ ↦ by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h : ![a₁ + a₂, b.unop] =
            Function.update (![a₁, b.unop] : Fin 2 → A) 0 (a₁ + a₂) := by
          ext k; fin_cases k <;> simp
        have h1 : (![a₁, b.unop] : Fin 2 → A) =
            Function.update (![a₁, b.unop] : Fin 2 → A) 0 a₁ := by
          ext k; fin_cases k <;> simp
        have h2 : (![a₂, b.unop] : Fin 2 → A) =
            Function.update (![a₁, b.unop] : Fin 2 → A) 0 a₂ := by
          ext k; fin_cases k <;> simp
        rw [h, (PiTensorProduct.tprod R).map_update_add, ← h1, ← h2]
      map_smul' := fun r a ↦ by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        have h : ![r • a, b.unop] =
            Function.update (![a, b.unop] : Fin 2 → A) 0 (r • a) := by
          ext k; fin_cases k <;> simp
        have h1 : (![a, b.unop] : Fin 2 → A) =
            Function.update (![a, b.unop] : Fin 2 → A) 0 a := by
          ext k; fin_cases k <;> simp
        rw [h, (PiTensorProduct.tprod R).map_update_smul, ← h1] }

/-- Canonical `R`-linear equivalence `⨂[R]^2 A ≃ₗ[R] A ⊗[R] Aᵐᵒᵖ` sending
`tprod ![a, b]` to `a ⊗ₜ op b`. -/
noncomputable def tensorTwoEquiv : (⨂[R]^2 A) ≃ₗ[R] (A ⊗[R] Aᵐᵒᵖ) :=
  LinearEquiv.ofLinearMap (PiTensorProduct.lift (tprodPairOp R A)) (pairOpToTensorTwo R A)
    (by
      ext a b
      simp [pairOpToTensorTwo, tprodPairOp, PiTensorProduct.lift.tprod])
    (by
      apply PiTensorProduct.ext
      ext c
      have hc : ![c 0, c 1] = c := by
        ext k; fin_cases k <;> rfl
      simp [pairOpToTensorTwo, tprodPairOp, PiTensorProduct.lift.tprod, hc])

@[simp]
theorem tensorTwoEquiv_tprod (c : Fin 2 → A) :
    tensorTwoEquiv R A (PiTensorProduct.tprod R c) = c 0 ⊗ₜ[R] MulOpposite.op (c 1) := by
  simp [tensorTwoEquiv, tprodPairOp, PiTensorProduct.lift.tprod]

@[simp]
theorem tensorTwoEquiv_symm_tmul (a : A) (b : Aᵐᵒᵖ) :
    (tensorTwoEquiv R A).symm (a ⊗ₜ[R] b) = PiTensorProduct.tprod R ![a, b.unop] := by
  simp [tensorTwoEquiv, pairOpToTensorTwo]

/-- Degree-`1` tensor evaluation coincides with `AlgHom.mulLeftRight R A` via `tensorTwoEquiv`. -/
theorem tensorEvalHomog_one_eq_mulLeftRight (p : ⨂[R]^2 A) (x : A) :
    tensorEvalHomog R A 1 p x = AlgHom.mulLeftRight R A (tensorTwoEquiv R A p) x := by
  refine PiTensorProduct.induction_on p ?_ ?_
  · intro r c
    rw [map_smul, Pi.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
      tensorEvalHomog_tprod, tensorTwoEquiv_tprod, AlgHom.mulLeftRight_apply,
      MulOpposite.unop_op, interleaveProd_one]
  · intro u v hu hv
    rw [map_add, Pi.add_apply, map_add, map_add, LinearMap.add_apply, hu, hv]

private def splitLastMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) ((⨂[R]^(n + 1) A) ⊗[R] A) where
  toFun c := PiTensorProduct.tprod R (Fin.init c) ⊗ₜ[R] c (Fin.last (n + 1))
  map_update_add' := by
    intro inst c i u v
    have h : inst = instDecidableEqFin (n + 2) := Subsingleton.elim _ _
    subst h
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hinit : ∀ w : A, Fin.init (Function.update c (Fin.last (n + 1)) w) = Fin.init c := by
        intro w; ext k
        simp [Fin.init]
      simp [hinit, TensorProduct.tmul_add]
    · have hinit : ∀ w : A, Fin.init (Function.update c j.castSucc w) =
          Function.update (Fin.init c) j w := by
        intro w; ext k
        by_cases hk : k = j
        · subst hk; simp [Fin.init]
        · have hk' : k.castSucc ≠ j.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
          simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne hk']
      simp [Function.update_of_ne (Fin.castSucc_ne_last j).symm, hinit,
        (PiTensorProduct.tprod R).map_update_add, TensorProduct.add_tmul]
  map_update_smul' := by
    intro inst c i r u
    have h : inst = instDecidableEqFin (n + 2) := Subsingleton.elim _ _
    subst h
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hinit : ∀ w : A, Fin.init (Function.update c (Fin.last (n + 1)) w) = Fin.init c := by
        intro w; ext k
        simp [Fin.init]
      simp [hinit, TensorProduct.tmul_smul]
    · have hinit : ∀ w : A, Fin.init (Function.update c j.castSucc w) =
          Function.update (Fin.init c) j w := by
        intro w; ext k
        by_cases hk : k = j
        · subst hk; simp [Fin.init]
        · have hk' : k.castSucc ≠ j.castSucc := fun h ↦ hk (Fin.castSucc_inj.mp h)
          simp [Fin.init, Function.update_of_ne hk, Function.update_of_ne hk']
      simp [Function.update_of_ne (Fin.castSucc_ne_last j).symm, hinit,
        (PiTensorProduct.tprod R).map_update_smul, TensorProduct.smul_tmul']

private noncomputable def unsplitLastLinear (n : ℕ) :
    ((⨂[R]^(n + 1) A) ⊗[R] A) →ₗ[R] (⨂[R]^(n + 2) A) :=
  (TensorPower.mulEquiv (R := R) (M := A) (n := n + 1) (m := 1)).toLinearMap ∘ₗ
    LinearMap.lTensor (⨂[R]^(n + 1) A) (tensorOneEquiv R A).symm.toLinearMap

/-- Canonical `R`-linear equivalence `⨂[R]^(n + 2) A ≃ₗ[R] (⨂[R]^(n + 1) A) ⊗[R] A` splitting
off the rightmost tensor factor. -/
noncomputable def tensorSplitLast (n : ℕ) :
    (⨂[R]^(n + 2) A) ≃ₗ[R] ((⨂[R]^(n + 1) A) ⊗[R] A) :=
  LinearEquiv.ofLinearMap (PiTensorProduct.lift (splitLastMultilinear R A n))
    (unsplitLastLinear R A n)
    (by
      apply TensorProduct.ext'
      intro t a
      refine PiTensorProduct.induction_on t ?_ ?_
      · intro r c
        rw [LinearMap.comp_apply, LinearMap.id_apply, ← TensorProduct.smul_tmul', map_smul,
          map_smul, unsplitLastLinear, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          LinearEquiv.coe_coe, LinearEquiv.coe_coe, tensorOneEquiv_symm_apply]
        have hmul :
            (TensorPower.mulEquiv (R := R) (M := A) (n := n + 1) (m := 1))
              (PiTensorProduct.tprod R c ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 ↦ a)) =
            PiTensorProduct.tprod R (Fin.append c (fun _ : Fin 1 ↦ a)) := by
          rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
        rw [hmul, PiTensorProduct.lift.tprod]
        simp [splitLastMultilinear, init_append_single, last_append_single]
      · intro u v hu hv
        simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply,
          LinearMap.id_apply] at hu hv ⊢
        rw [hu, hv])
    (by
      apply PiTensorProduct.ext
      ext c
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
        LinearMap.comp_apply, LinearMap.id_apply, PiTensorProduct.lift.tprod]
      change unsplitLastLinear R A n
          (PiTensorProduct.tprod R (Fin.init c) ⊗ₜ[R] c (Fin.last (n + 1))) =
        PiTensorProduct.tprod R c
      rw [unsplitLastLinear, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, tensorOneEquiv_symm_apply]
      have hmul :
          (TensorPower.mulEquiv (R := R) (M := A) (n := n + 1) (m := 1))
            (PiTensorProduct.tprod R (Fin.init c) ⊗ₜ[R]
              PiTensorProduct.tprod R (fun _ : Fin 1 ↦ c (Fin.last (n + 1)))) =
          PiTensorProduct.tprod R
            (Fin.append (Fin.init c) (fun _ : Fin 1 ↦ c (Fin.last (n + 1)))) := by
        rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
      rw [hmul, append_init_last])

@[simp]
theorem tensorSplitLast_tprod (n : ℕ) (c : Fin (n + 2) → A) :
    tensorSplitLast R A n (PiTensorProduct.tprod R c) =
      PiTensorProduct.tprod R (Fin.init c) ⊗ₜ[R] c (Fin.last (n + 1)) := by
  simp [tensorSplitLast, PiTensorProduct.lift.tprod, splitLastMultilinear]

@[simp]
theorem tensorSplitLast_symm_tprod_tmul (n : ℕ) (c : Fin (n + 1) → A) (a : A) :
    (tensorSplitLast R A n).symm (PiTensorProduct.tprod R c ⊗ₜ[R] a) =
      PiTensorProduct.tprod R (Fin.append c (fun _ : Fin 1 ↦ a)) := by
  apply (tensorSplitLast R A n).injective
  simp [init_append_single, last_append_single]

/-- Inductive evaluation identity for `tensorEvalMulti` under `tensorSplitLast`:
`(t ⊗ₜ a) ∘ (x₀, ..., xₙ) = (t ∘ (x₀, ..., x_{n-1})) * xₙ * a`. -/
theorem tensorEvalMulti_splitLast_symm (n : ℕ) (t : ⨂[R]^(n + 1) A) (a : A)
    (x : Fin (n + 1) → A) :
    tensorEvalMulti R A (n + 1) ((tensorSplitLast R A n).symm (t ⊗ₜ[R] a)) x =
      tensorEvalMulti R A n t (Fin.init x) * x (Fin.last n) * a := by
  refine PiTensorProduct.induction_on t ?_ ?_
  · intro r c
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, smul_apply,
      tensorSplitLast_symm_tprod_tmul, tensorEvalMulti_tprod, interleaveProd_succ,
      init_append_single, last_append_single, map_smul, smul_apply, tensorEvalMulti_tprod,
      smul_mul_assoc, smul_mul_assoc]
  · intro u v hu hv
    rw [TensorProduct.add_tmul, map_add, map_add, add_apply, hu, hv,
      map_add, add_apply, add_mul, add_mul]

/-- Homogeneous specialization of `tensorEvalMulti_splitLast_symm`:
`(t ⊗ₜ a) ∘ x^{n+1} = (t ∘ x^n) * x * a`. -/
theorem tensorEvalHomog_splitLast_symm (n : ℕ) (t : ⨂[R]^(n + 1) A) (a x : A) :
    tensorEvalHomog R A (n + 1) ((tensorSplitLast R A n).symm (t ⊗ₜ[R] a)) x =
      tensorEvalHomog R A n t x * x * a := by
  have h := tensorEvalMulti_splitLast_symm R A n t a (fun _ ↦ x)
  exact h

end TensorEquivs

/-! ### Tensor Polynomials and the Contraction Product `*` -/

section TensorPolynomials

variable (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- The direct sum `A[x] = ⨁_{n=0}^∞ A^{(n+1)⊗}` of tensor polynomials over an `R`-algebra `A`
(Section 2, Definition `Polynomial over algebra`). -/
abbrev TensorPoly : Type _ := ⨁ n : ℕ, ⨂[R]^(n + 1) A

/-- Evaluation of a tensor polynomial `p = ∑ᵢ pᵢ ∈ ⨁ n, ⨂[R]^(n + 1) A` as a function `A → A`,
`evalTensorPoly R A p x = ∑ᵢ (pᵢ ∘ x^i)`. -/
noncomputable def evalTensorPoly : TensorPoly R A →ₗ[R] (A → A) :=
  DirectSum.toModule R ℕ (A → A) (fun n ↦ tensorEvalHomog R A n)

@[simp]
theorem evalTensorPoly_of (n : ℕ) (t : ⨂[R]^(n + 1) A) (x : A) :
    evalTensorPoly R A (DirectSum.of (fun k : ℕ ↦ ⨂[R]^(k + 1) A) n t) x =
      tensorEvalHomog R A n t x := by
  change DirectSum.toModule R ℕ (A → A) (fun n ↦ tensorEvalHomog R A n)
      (DirectSum.lof R ℕ (fun k : ℕ ↦ ⨂[R]^(k + 1) A) n t) x = tensorEvalHomog R A n t x
  rw [DirectSum.toModule_lof]

@[simp]
theorem evalTensorPoly_add (p q : TensorPoly R A) (x : A) :
    evalTensorPoly R A (p + q) x = evalTensorPoly R A p x + evalTensorPoly R A q x := by
  simp [map_add]

@[simp]
theorem evalTensorPoly_sub (p q : TensorPoly R A) (x : A) :
    evalTensorPoly R A (p - q) x = evalTensorPoly R A p x - evalTensorPoly R A q x := by
  simp [map_sub]

@[simp]
theorem evalTensorPoly_zero (x : A) :
    evalTensorPoly R A 0 x = 0 := by
  simp

@[simp]
theorem evalTensorPoly_smul (r : R) (p : TensorPoly R A) (x : A) :
    evalTensorPoly R A (r • p) x = r • evalTensorPoly R A p x := by
  simp [map_smul]

/-- Concatenation of two coefficient tuples `a : Fin (n + 1) → A` and `b : Fin (m + 1) → A`
multiplying the boundary entries `a (Fin.last n) * b 0`. -/
def contractTuple (n m : ℕ) (a : Fin (n + 1) → A) (b : Fin (m + 1) → A) :
    Fin (n + m + 1) → A := fun i ↦
  if h1 : i.1 < n then
    a ⟨i.1, by omega⟩
  else if h2 : i.1 = n then
    a (Fin.last n) * b 0
  else
    b ⟨i.1 - n, by omega⟩

theorem contractTuple_zero_right (n : ℕ) (a : Fin (n + 1) → A) (b : Fin 1 → A) :
    contractTuple A n 0 a b = Function.update a (Fin.last n) (a (Fin.last n) * b 0) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [contractTuple]
  · simp only [contractTuple, Fin.val_castSucc, j.isLt, dite_true,
      Function.update_of_ne (Fin.castSucc_ne_last j)]
    rfl

theorem init_contractTuple_succ (n m : ℕ) (a : Fin (n + 1) → A) (b : Fin (m + 2) → A) :
    Fin.init (contractTuple A n (m + 1) a b) = contractTuple A n m a (Fin.init b) := by
  ext i
  simp only [Fin.init, contractTuple, Fin.val_castSucc]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rfl

theorem last_contractTuple_succ (n m : ℕ) (a : Fin (n + 1) → A) (b : Fin (m + 2) → A) :
    contractTuple A n (m + 1) a b (Fin.last (n + m + 1)) = b (Fin.last (m + 1)) := by
  simp only [contractTuple, Fin.val_last]
  have h1 : ¬ (n + m + 1 < n) := by omega
  have h2 : ¬ (n + m + 1 = n) := by omega
  simp only [h1, h2, dite_false]
  congr 1
  ext
  simp only [Fin.val_last]
  omega

theorem interleaveProd_contractTuple (n : ℕ) (a : Fin (n + 1) → A) :
    ∀ (m : ℕ) (b : Fin (m + 1) → A) (x : A),
      interleaveProd (n + m) (contractTuple A n m a b) (fun _ ↦ x) =
        interleaveProd n a (fun _ ↦ x) * interleaveProd m b (fun _ ↦ x)
  | 0, b, x => by
      rw [contractTuple_zero_right]
      cases n with
      | zero =>
          simp [interleaveProd]
      | succ k =>
          have hinit : Fin.init (Function.update a (Fin.last (k + 1))
              (a (Fin.last (k + 1)) * b 0)) = Fin.init a := by
            ext j
            simp [Fin.init]
          simp only [interleaveProd_succ, interleaveProd_zero, Function.update_self, hinit,
            mul_assoc]
  | m + 1, b, x => by
      change interleaveProd ((n + m) + 1) (contractTuple A n (m + 1) a b) (fun _ ↦ x) =
        interleaveProd n a (fun _ ↦ x) * interleaveProd (m + 1) b (fun _ ↦ x)
      rw [interleaveProd_succ, init_contractTuple_succ, last_contractTuple_succ]
      have hinitx : Fin.init (fun _ : Fin (n + m + 1) ↦ x) = fun _ : Fin (n + m) ↦ x := rfl
      rw [hinitx, interleaveProd_contractTuple n a m (Fin.init b) x, interleaveProd_succ]
      have hinitx' : Fin.init (fun _ : Fin (m + 1) ↦ x) = fun _ : Fin m ↦ x := rfl
      rw [hinitx', mul_assoc, mul_assoc, mul_assoc]

private theorem contractTuple_update_left (n m : ℕ) (a : Fin (n + 1) → A) (b : Fin (m + 1) → A)
    (j : Fin (n + 1)) (w : A) :
    contractTuple A n m (Function.update a j w) b =
      if hj : j.1 < n then
        Function.update (contractTuple A n m a b) ⟨j.1, by omega⟩ w
      else
        Function.update (contractTuple A n m a b) ⟨n, by omega⟩ (w * b 0) := by
  ext i
  by_cases hj : j.1 < n
  · simp only [hj, dite_true]
    by_cases hi : i = ⟨j.1, by omega⟩
    · subst hi
      simp [contractTuple, hj]
    · rw [Function.update_of_ne hi]
      simp only [contractTuple]
      split_ifs with h1 h2
      · have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ j := by
          intro heq
          have hval : i.1 = j.1 := congrArg Fin.val heq
          exact hi (Fin.ext hval)
        exact Function.update_of_ne hne w a
      · have hne : Fin.last n ≠ j := by
          intro heq
          have hval : n = j.1 := congrArg Fin.val heq
          omega
        rw [Function.update_of_ne hne]
      · rfl
  · simp only [hj, dite_false]
    have hjval : j.1 = n := by
      have := j.isLt
      omega
    have hjeq : j = Fin.last n := Fin.ext hjval
    subst hjeq
    by_cases hi : i = ⟨n, by omega⟩
    · subst hi
      simp [contractTuple]
    · rw [Function.update_of_ne hi]
      have hine : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
      simp only [contractTuple, hine, dite_false]
      split_ifs with h1
      · have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
          intro heq
          have hval : i.1 = n := congrArg Fin.val heq
          omega
        exact Function.update_of_ne hne w a
      · rfl

private theorem contractTuple_update_right (n m : ℕ) (a : Fin (n + 1) → A) (b : Fin (m + 1) → A)
    (k : Fin (m + 1)) (w : A) :
    contractTuple A n m a (Function.update b k w) =
      if hk : k.1 = 0 then
        Function.update (contractTuple A n m a b) ⟨n, by omega⟩ (a (Fin.last n) * w)
      else
        Function.update (contractTuple A n m a b) ⟨n + k.1, by omega⟩ w := by
  ext i
  by_cases hk : k.1 = 0
  · simp only [hk, dite_true]
    have hkeq : k = 0 := Fin.ext hk
    subst hkeq
    by_cases hi : i = ⟨n, by omega⟩
    · subst hi
      simp [contractTuple]
    · rw [Function.update_of_ne hi]
      have hine : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
      simp only [contractTuple, hine, dite_false]
      split_ifs with h1
      · rfl
      · have hne : (⟨i.1 - n, by omega⟩ : Fin (m + 1)) ≠ 0 := by
          intro heq
          have hval : i.1 - n = 0 := congrArg Fin.val heq
          omega
        exact Function.update_of_ne hne w b
  · simp only [hk, dite_false]
    by_cases hi : i = ⟨n + k.1, by omega⟩
    · subst hi
      rw [Function.update_self]
      simp only [contractTuple]
      have h1 : ¬ (n + k.1 < n) := by omega
      have h2 : ¬ (n + k.1 = n) := by omega
      simp only [h1, h2, dite_false]
      have hsub : (⟨n + k.1 - n, by omega⟩ : Fin (m + 1)) = k :=
        Fin.ext (Nat.add_sub_cancel_left n k.1)
      rw [hsub, Function.update_self]
    · rw [Function.update_of_ne hi]
      simp only [contractTuple]
      split_ifs with h1 h2
      · rfl
      · have hne : (0 : Fin (m + 1)) ≠ k := fun h ↦ hk (congrArg Fin.val h).symm
        rw [Function.update_of_ne hne]
      · have hne : (⟨i.1 - n, by omega⟩ : Fin (m + 1)) ≠ k := by
          intro heq
          have hval : i.1 - n = k.1 := congrArg Fin.val heq
          have hi_eq : i.1 = n + k.1 := by omega
          exact hi (Fin.ext hi_eq)
        exact Function.update_of_ne hne w b

private noncomputable def contractMultilinearRight (n m : ℕ) (a : Fin (n + 1) → A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) (⨂[R]^(n + m + 1) A) where
  toFun b := PiTensorProduct.tprod R (contractTuple A n m a b)
  map_update_add' := by
    intro inst b k u v
    have h : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
    subst h
    rw [contractTuple_update_right, contractTuple_update_right, contractTuple_update_right]
    split_ifs with hk
    · rw [mul_add, (PiTensorProduct.tprod R).map_update_add]
    · rw [(PiTensorProduct.tprod R).map_update_add]
  map_update_smul' := by
    intro inst b k r u
    have h : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
    subst h
    rw [contractTuple_update_right, contractTuple_update_right]
    split_ifs with hk
    · rw [mul_smul_comm, (PiTensorProduct.tprod R).map_update_smul]
    · rw [(PiTensorProduct.tprod R).map_update_smul]

private noncomputable def contractMultilinearLeft (n m : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A)
      ((⨂[R]^(m + 1) A) →ₗ[R] (⨂[R]^(n + m + 1) A)) where
  toFun a := PiTensorProduct.lift (contractMultilinearRight R A n m a)
  map_update_add' := by
    intro inst a j u v
    have h : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
    subst h
    apply PiTensorProduct.ext
    ext b
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
      PiTensorProduct.lift.tprod, contractMultilinearRight, MultilinearMap.coe_mk]
    rw [contractTuple_update_left, contractTuple_update_left, contractTuple_update_left]
    split_ifs with hj
    · rw [(PiTensorProduct.tprod R).map_update_add]
    · rw [add_mul, (PiTensorProduct.tprod R).map_update_add]
  map_update_smul' := by
    intro inst a j r u
    have h : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
    subst h
    apply PiTensorProduct.ext
    ext b
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
      PiTensorProduct.lift.tprod, contractMultilinearRight, MultilinearMap.coe_mk]
    rw [contractTuple_update_left, contractTuple_update_left]
    split_ifs with hj
    · rw [(PiTensorProduct.tprod R).map_update_smul]
    · rw [smul_mul_assoc, (PiTensorProduct.tprod R).map_update_smul]

/-- The bilinear contraction product `* : (⨂[R]^(n + 1) A) × (⨂[R]^(m + 1) A) → ⨂[R]^(n + m + 1) A`
mapping `(a₀ ⊗ ... ⊗ aₙ) * (b₀ ⊗ ... ⊗ bₘ) = a₀ ⊗ ... ⊗ a_{n-1} ⊗ (aₙ * b₀) ⊗ b₁ ⊗ ... ⊗ bₘ`
(Section 3, Definition `polynomial*polynomial`). -/
noncomputable def tensorPolyMul (n m : ℕ) :
    (⨂[R]^(n + 1) A) →ₗ[R] (⨂[R]^(m + 1) A) →ₗ[R] (⨂[R]^(n + m + 1) A) :=
  PiTensorProduct.lift (contractMultilinearLeft R A n m)

@[simp]
theorem tensorPolyMul_tprod (n m : ℕ) (a : Fin (n + 1) → A) (b : Fin (m + 1) → A) :
    tensorPolyMul R A n m (PiTensorProduct.tprod R a) (PiTensorProduct.tprod R b) =
      PiTensorProduct.tprod R (contractTuple A n m a b) := by
  simp [tensorPolyMul, PiTensorProduct.lift.tprod, contractMultilinearLeft,
    contractMultilinearRight]

/-- Theorem `(a*b)x=(ax)(bx)` (Section 3): for any tensors `a ∈ ⨂[R]^(n + 1) A` and
`b ∈ ⨂[R]^(m + 1) A`, `(a * b) ∘ x^{n + m} = (a ∘ x^n) * (b ∘ x^m)`. -/
theorem tensorEvalHomog_tensorPolyMul (n m : ℕ) (a : ⨂[R]^(n + 1) A) (b : ⨂[R]^(m + 1) A)
    (x : A) :
    tensorEvalHomog R A (n + m) (tensorPolyMul R A n m a b) x =
      tensorEvalHomog R A n a x * tensorEvalHomog R A m b x := by
  refine PiTensorProduct.induction_on a ?_ ?_
  · intro r fa
    refine PiTensorProduct.induction_on b ?_ ?_
    · intro s fb
      simp only [map_smul, LinearMap.smul_apply, tensorPolyMul_tprod, tensorEvalHomog_tprod,
        Pi.smul_apply, smul_mul_assoc, mul_smul_comm]
      rw [interleaveProd_contractTuple]
    · intro b₁ b₂ hb₁ hb₂
      simp only [map_add, Pi.add_apply, mul_add, hb₁, hb₂]
  · intro a₁ a₂ ha₁ ha₂
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, ha₁, ha₂]

/-- Bilinear multiplication on the full tensor polynomial direct sum `TensorPoly R A`, extending
`tensorPolyMul` by bilinearity across homogeneous components. -/
noncomputable def mulTensorPoly : TensorPoly R A →ₗ[R] TensorPoly R A →ₗ[R] TensorPoly R A :=
  DirectSum.toModule R ℕ (TensorPoly R A →ₗ[R] TensorPoly R A) fun n ↦
    { toFun := fun a ↦
        DirectSum.toModule R ℕ (TensorPoly R A) fun m ↦
          (DirectSum.lof R ℕ (fun k ↦ ⨂[R]^(k + 1) A) (n + m)).comp (tensorPolyMul R A n m a)
      map_add' := fun a₁ a₂ ↦ by
        apply DirectSum.linearMap_ext
        intro m; ext b
        simp [map_add]
      map_smul' := fun r a ↦ by
        apply DirectSum.linearMap_ext
        intro m; ext b
        simp [map_smul] }

@[simp]
theorem mulTensorPoly_of (n m : ℕ) (a : ⨂[R]^(n + 1) A) (b : ⨂[R]^(m + 1) A) :
    mulTensorPoly R A (DirectSum.of (fun k : ℕ ↦ ⨂[R]^(k + 1) A) n a)
        (DirectSum.of (fun k : ℕ ↦ ⨂[R]^(k + 1) A) m b) =
      DirectSum.of (fun k : ℕ ↦ ⨂[R]^(k + 1) A) (n + m) (tensorPolyMul R A n m a b) := by
  change (DirectSum.toModule R ℕ (TensorPoly R A →ₗ[R] TensorPoly R A) _)
      (DirectSum.lof R ℕ (fun k : ℕ ↦ ⨂[R]^(k + 1) A) n a)
      (DirectSum.lof R ℕ (fun k : ℕ ↦ ⨂[R]^(k + 1) A) m b) = _
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

/-- Evaluation of a product of tensor polynomials equals the pointwise product of evaluations:
`(p * q)(x) = p(x) * q(x)`. -/
theorem evalTensorPoly_mul (p q : TensorPoly R A) (x : A) :
    evalTensorPoly R A (mulTensorPoly R A p q) x =
      evalTensorPoly R A p x * evalTensorPoly R A q x := by
  refine DirectSum.induction_on p (by simp) (fun n a ↦ ?_) (fun p₁ p₂ hp₁ hp₂ ↦ by
    simp only [map_add, LinearMap.add_apply, evalTensorPoly_add, add_mul, hp₁, hp₂])
  refine DirectSum.induction_on q (by simp) (fun m b ↦ ?_) (fun q₁ q₂ hq₁ hq₂ ↦ by
    simp only [map_add, evalTensorPoly_add, mul_add, hq₁, hq₂])
  rw [mulTensorPoly_of, evalTensorPoly_of, evalTensorPoly_of, evalTensorPoly_of,
    tensorEvalHomog_tensorPolyMul]

end TensorPolynomials

end Papers.arxiv_2112_00613
