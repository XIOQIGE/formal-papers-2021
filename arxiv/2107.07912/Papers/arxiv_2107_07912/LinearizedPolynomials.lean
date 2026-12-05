module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, James Dixon, "The equivalence
   of linear codes implies semi-linear equivalence", arXiv:2107.07912 (v1),
   https://arxiv.org/abs/2107.07912. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Frobenius
public import Papers.arxiv_2107_07912.CodeEquivalence

import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Linearized $p$-Polynomials, Frobenius Automorphisms, and Equation (7)

This module formalizes the linearized $p$-polynomial representation of additive endomorphisms of
$\mathbb{F}_{p^h}$, iterated Frobenius ring automorphisms, and the coefficient scaling equation
Equation (7) from Section 2 of Simeon Ball and James Dixon,
*The equivalence of linear codes implies semi-linear equivalence* (`arXiv:2107.07912v1`), proved
under standard Lean axioms:

1. **Linearized $p$-polynomial evaluation and additive homomorphism
   (`linearizedPolyEval`, `linearizedPolyAddMonoidHom`, `linearizedPolyAddEquiv`)**:
   evaluation of $\sum_{i=0}^{h-1} c_i x^{p^i}$ on a field $F$ of characteristic $p$, additivity,
   uniqueness via polynomial root counting (`eq_zero_of_forall_linearizedPolyEval_eq_zero`),
   injectivity (`injective_linearizedPolyAddMonoidHom`), and bijectivity onto `F →+ F` when
   $|F| = p^h$ (`bijective_linearizedPolyAddMonoidHom`, `linearizedPolyAddEquiv`).
2. **Equation (7) (`mul_coeff_eq_coeff_mul_pow`)**:
   if $\beta_{jr} \sum_i c_{ji} x^{p^i} = \sum_i c_{ri} (\alpha_{jr} x)^{p^i}$ for all
   $x \in \mathbb{F}_{p^h}$, then $\beta_{jr} c_{ji} = c_{ri} \alpha_{jr}^{p^i}$ for every
   $0 \le i < h$.
3. **Iterated Frobenius ring automorphisms (`frobeniusPowRingEquiv`)**:
   the field automorphism $x \mapsto x^{p^n}$ on a finite field of characteristic $p$, together
   with its evaluation and $n = 0$ identity laws (`frobeniusPowRingEquiv_apply`,
   `frobeniusPowRingEquiv_zero`).

## Main declarations

* `Papers.arxiv_2107_07912.linearizedPolyEval`,
  `Papers.arxiv_2107_07912.linearizedPolyEval_apply`,
  `Papers.arxiv_2107_07912.linearizedPolyEval_zero`,
  `Papers.arxiv_2107_07912.linearizedPolyEval_add`: evaluation and additivity of linearized
  $p$-polynomials.
* `Papers.arxiv_2107_07912.linearizedPolyAddMonoidHom`,
  `Papers.arxiv_2107_07912.linearizedPolyAddMonoidHom_apply`: bundled additive endomorphism
  `F →+ F` induced by coefficients `c : Fin h → F`.
* `Papers.arxiv_2107_07912.eq_zero_of_forall_linearizedPolyEval_eq_zero`,
  `Papers.arxiv_2107_07912.injective_linearizedPolyAddMonoidHom`,
  `Papers.arxiv_2107_07912.bijective_linearizedPolyAddMonoidHom`,
  `Papers.arxiv_2107_07912.linearizedPolyAddEquiv`: unique representation of additive maps
  `F →+ F` as linearized $p$-polynomials over a finite field with $|F| = p^h$.
* `Papers.arxiv_2107_07912.mul_coeff_eq_coeff_mul_pow`: Equation (7).
* `Papers.arxiv_2107_07912.frobeniusPowRingEquiv`,
  `Papers.arxiv_2107_07912.frobeniusPowRingEquiv_apply`,
  `Papers.arxiv_2107_07912.frobeniusPowRingEquiv_zero`: iterated Frobenius ring automorphism
  $x \mapsto x^{p^n}$ on finite fields of characteristic $p$.

## Source correspondence

* `main.tex` (`arXiv:2107.07912v1`):
  * Section 2, lines 240–245: representation of additive maps on $\mathbb{F}_{p^h}$ by
    linearized $p$-polynomials $x \mapsto \sum_{i=0}^{h-1} c_i x^{p^i}$.
  * Section 2, line 286 (`\label{bigeqn}`, Equation (7)): coefficient identity
    $\beta_{jr} c_{ji} = c_{ri} \alpha_{jr}^{p^i}$.
-/

public section

namespace Papers.arxiv_2107_07912

/-! ### Linearized $p$-polynomials, Frobenius powers, and Equation (7) -/

section LinearizedPolynomials

variable {F : Type*} [Field F]

/-- Evaluation of the linearized $p$-polynomial $\sum_{i=0}^{h-1} c_i x^{p^i}$ with coefficients
`c : Fin h → F` at `x : F`. -/
def linearizedPolyEval (p : ℕ) {h : ℕ} (c : Fin h → F) (x : F) : F :=
  ∑ i : Fin h, c i * x ^ (p ^ (i : ℕ))

/-- Defining sum formula for `linearizedPolyEval`. -/
@[simp, grind =]
theorem linearizedPolyEval_apply (p : ℕ) {h : ℕ} (c : Fin h → F) (x : F) :
    linearizedPolyEval p c x = ∑ i : Fin h, c i * x ^ (p ^ (i : ℕ)) := by rfl

/-- Every linearized $p$-polynomial maps `0` to `0`. -/
theorem linearizedPolyEval_zero (p : ℕ) [Fact (Nat.Prime p)] {h : ℕ} (c : Fin h → F) :
    linearizedPolyEval p c 0 = 0 := by
  have hp : ∀ i : Fin h, p ^ (i : ℕ) ≠ 0 :=
    fun i ↦ pow_ne_zero (i : ℕ) (Fact.out : Nat.Prime p).ne_zero
  simp [linearizedPolyEval_apply, zero_pow (hp _)]

/-- Over a field `F` of prime characteristic `p`, `linearizedPolyEval p c` is additive:
$\sum_i c_i (x + y)^{p^i} = \sum_i c_i x^{p^i} + \sum_i c_i y^{p^i}$. -/
theorem linearizedPolyEval_add (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {h : ℕ} (c : Fin h → F) (x y : F) :
    linearizedPolyEval p c (x + y) = linearizedPolyEval p c x + linearizedPolyEval p c y := by
  simp only [linearizedPolyEval_apply, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

/-- Bundled additive endomorphism `F →+ F` induced by the linearized $p$-polynomial with
coefficients `c : Fin h → F`. -/
def linearizedPolyAddMonoidHom (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {h : ℕ} (c : Fin h → F) : F →+ F where
  toFun := linearizedPolyEval p c
  map_zero' := linearizedPolyEval_zero p c
  map_add' := linearizedPolyEval_add p c

/-- Pointwise evaluation of `linearizedPolyAddMonoidHom p c`. -/
@[simp, grind =]
theorem linearizedPolyAddMonoidHom_apply (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {h : ℕ} (c : Fin h → F) (x : F) :
    linearizedPolyAddMonoidHom p c x = ∑ i : Fin h, c i * x ^ (p ^ (i : ℕ)) := by rfl

/-- If a linearized $p$-polynomial $\sum_{i=0}^{h-1} c_i x^{p^i}$ vanishes at every element of a
finite field `F` of cardinality `p ^ h`, then all its coefficients `c i` are zero. -/
theorem eq_zero_of_forall_linearizedPolyEval_eq_zero [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] {h : ℕ} (hcard : Fintype.card F = p ^ h)
    {c : Fin h → F} (heval : ∀ x : F, linearizedPolyEval p c x = 0) :
    c = 0 := by
  classical
  ext i₀
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpos : 0 < h := Nat.zero_lt_of_lt i₀.isLt
  let P : Polynomial F := ∑ i : Fin h, Polynomial.monomial (p ^ (i : ℕ)) (c i)
  have hP_eval : ∀ x : F, P.eval x = 0 := by
    intro x
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    exact heval x
  have hP_coeff : ∀ i : Fin h, P.coeff (p ^ (i : ℕ)) = c i := by
    intro i
    have hsum_c : P.coeff (p ^ (i : ℕ)) =
        ∑ j : Fin h, (Polynomial.monomial (p ^ (j : ℕ)) (c j)).coeff (p ^ (i : ℕ)) :=
      map_sum (Polynomial.lcoeff F (p ^ (i : ℕ))) _ _
    rw [hsum_c]
    simp only [Polynomial.coeff_monomial]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hji
      have hpow_ne : p ^ (j : ℕ) ≠ p ^ (i : ℕ) := fun hpow ↦
        hji (Fin.ext (Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hpow))
      simp [hpow_ne]
  have hP_deg : P.natDegree ≤ p ^ (h - 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hsum_c : P.coeff n =
        ∑ j : Fin h, (Polynomial.monomial (p ^ (j : ℕ)) (c j)).coeff n :=
      map_sum (Polynomial.lcoeff F n) _ _
    rw [hsum_c]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_monomial]
    have hj_le : (j : ℕ) ≤ h - 1 := Nat.le_sub_one_of_lt j.isLt
    have hpow_le : p ^ (j : ℕ) ≤ p ^ (h - 1) :=
      Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hj_le
    have hne : p ^ (j : ℕ) ≠ n := by omega
    simp [hne]
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hsub : (Finset.univ : Finset F).val ⊆ P.roots := by
      rw [Multiset.subset_iff]
      intro x _
      exact (Polynomial.mem_roots hP_ne).mpr (hP_eval x)
    have hcard_le : Fintype.card F ≤ P.natDegree := by
      have h1 : Fintype.card F ≤ P.roots.toFinset.card := by
        simpa using Finset.card_le_card (fun x hx ↦ Multiset.mem_toFinset.mpr (hsub hx))
      exact h1.trans ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
    have hpow_lt : p ^ (h - 1) < Fintype.card F := by
      rw [hcard]
      exact Nat.pow_lt_pow_right hp1 (Nat.sub_lt hpos Nat.one_pos)
    omega
  have hc := hP_coeff i₀
  rw [hP_zero, Polynomial.coeff_zero] at hc
  exact hc.symm

/-- The coefficient-to-homomorphism map `linearizedPolyAddMonoidHom p : (Fin h → F) → (F →+ F)` is
injective over any finite field `F` of cardinality `p ^ h`. -/
theorem injective_linearizedPolyAddMonoidHom [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h) :
    Function.Injective (linearizedPolyAddMonoidHom (F := F) p (h := h)) := by
  intro c₁ c₂ h12
  have hdiff : ∀ x : F, linearizedPolyEval p (c₁ - c₂) x = 0 := by
    intro x
    have hx : linearizedPolyAddMonoidHom p c₁ x = linearizedPolyAddMonoidHom p c₂ x :=
      congrArg (fun f : F →+ F ↦ f x) h12
    simp only [linearizedPolyAddMonoidHom_apply] at hx
    simp only [linearizedPolyEval_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hx,
      sub_self]
  exact sub_eq_zero.mp (eq_zero_of_forall_linearizedPolyEval_eq_zero p hcard hdiff)

private lemma exists_zmod_addMonoidHom_equiv [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) F] {h : ℕ}
    (hcard : Fintype.card F = p ^ h) :
    Nonempty ((Fin h → F) ≃ (F →+ F)) := by
  have hfin : Module.finrank (ZMod p) F = h := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card p, hcard] at hpow
    exact (Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le hpow).symm
  let b : Module.Basis (Fin h) (ZMod p) F := Module.finBasisOfFinrankEq (ZMod p) F hfin
  exact ⟨(b.constr (ZMod p)).toEquiv.trans (AddMonoidHom.toZModLinearMapEquiv p).symm.toEquiv⟩

/-- Over a finite field `F` of characteristic `p` with `Fintype.card F = p ^ h`, every additive
map `F →+ F` is uniquely represented by a linearized $p$-polynomial
$x \mapsto \sum_{i=0}^{h-1} c_i x^{p^i}$. -/
theorem bijective_linearizedPolyAddMonoidHom [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h) :
    Function.Bijective (linearizedPolyAddMonoidHom (F := F) p (h := h)) := by
  classical
  let instMod : Module (ZMod p) F := AddCommGroup.zmodModule fun x ↦ by
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  obtain ⟨e⟩ := @exists_zmod_addMonoidHom_equiv F _ _ p _ instMod h hcard
  have hinj : Function.Injective (e.symm ∘ linearizedPolyAddMonoidHom (F := F) p (h := h)) :=
    e.symm.injective.comp (injective_linearizedPolyAddMonoidHom p hcard)
  have hbij : Function.Bijective (e.symm ∘ linearizedPolyAddMonoidHom (F := F) p (h := h)) :=
    Finite.injective_iff_bijective.mp hinj
  exact (Function.Bijective.of_comp_iff' e.symm.bijective _).mp hbij

/-- Bundled additive equivalence `(Fin h → F) ≃+ (F →+ F)` identifying coefficient vectors with
additive endomorphisms of a finite field `F` of cardinality `p ^ h` via linearized
$p$-polynomials. -/
noncomputable def linearizedPolyAddEquiv [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h) :
    (Fin h → F) ≃+ (F →+ F) :=
  AddEquiv.ofBijective
    ({ toFun := linearizedPolyAddMonoidHom p
       map_zero' := by
         ext x
         simp
       map_add' := fun c₁ c₂ ↦ by
         ext x
         simp [add_mul, Finset.sum_add_distrib] } : (Fin h → F) →+ (F →+ F))
    (bijective_linearizedPolyAddMonoidHom p hcard)

/-- Pointwise evaluation of `linearizedPolyAddEquiv p hcard c` at `x : F`. -/
@[simp, grind =]
theorem linearizedPolyAddEquiv_apply [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h)
    (c : Fin h → F) (x : F) :
    linearizedPolyAddEquiv p hcard c x = ∑ i : Fin h, c i * x ^ (p ^ (i : ℕ)) := by rfl

/-- **Coefficient scaling relation for linearized $p$-polynomials**: if two linearized
$p$-polynomials with coefficients `c_inl : Fin h → F` and `c_inr : Fin h → F` satisfy
`β_jr * (∑ i, c_inl i * x^(p^i)) = ∑ i, c_inr i * (α_jr * x)^(p^i)` for all `x : F`, then
`β_jr * c_inl i = c_inr i * α_jr^(p^i)` for every `i : Fin h`. -/
theorem mul_coeff_eq_coeff_mul_pow [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {h : ℕ} (hcard : Fintype.card F = p ^ h)
    {α_jr β_jr : F} {c_inl c_inr : Fin h → F}
    (hrel : ∀ x : F,
      β_jr * linearizedPolyEval p c_inl x = linearizedPolyEval p c_inr (α_jr * x))
    (i : Fin h) :
    β_jr * c_inl i = c_inr i * α_jr ^ (p ^ (i : ℕ)) := by
  have hhom :
      linearizedPolyAddMonoidHom p (fun l : Fin h ↦ β_jr * c_inl l) =
        linearizedPolyAddMonoidHom p (fun l : Fin h ↦ c_inr l * α_jr ^ (p ^ (l : ℕ))) := by
    ext x
    simp only [linearizedPolyAddMonoidHom_apply]
    calc ∑ l : Fin h, β_jr * c_inl l * x ^ (p ^ (l : ℕ))
        = β_jr * linearizedPolyEval p c_inl x := by
            rw [linearizedPolyEval_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = linearizedPolyEval p c_inr (α_jr * x) := hrel x
      _ = ∑ l : Fin h, c_inr l * α_jr ^ (p ^ (l : ℕ)) * x ^ (p ^ (l : ℕ)) := by
            rw [linearizedPolyEval_apply]
            refine Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, mul_assoc]
  exact congrFun (injective_linearizedPolyAddMonoidHom p hcard hhom) i

/-- The $p^n$-th power Frobenius ring automorphism $x \mapsto x^{p^n}$ of a finite field `F` of
prime characteristic `p`. -/
noncomputable def frobeniusPowRingEquiv [Finite F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (n : ℕ) : F ≃+* F :=
  RingEquiv.ofBijective (iterateFrobenius F p n)
    (Finite.injective_iff_bijective.mp (iterateFrobenius F p n).injective)

/-- Pointwise evaluation of `frobeniusPowRingEquiv p n` at `x : F`. -/
@[simp, grind =]
theorem frobeniusPowRingEquiv_apply [Finite F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (n : ℕ) (x : F) :
    frobeniusPowRingEquiv p n x = x ^ (p ^ n) := by rfl

/-- At exponent `n = 0`, `frobeniusPowRingEquiv p 0` is the identity ring automorphism. -/
@[simp]
theorem frobeniusPowRingEquiv_zero [Finite F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] :
    frobeniusPowRingEquiv (F := F) p 0 = RingEquiv.refl F := by
  ext x
  simp

end LinearizedPolynomials

end Papers.arxiv_2107_07912
