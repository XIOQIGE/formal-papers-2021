module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import Mathlib.Data.Finset.Sort
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.FieldTheory.Finite.Polynomial

/-!
# Finite-Field Vanishing and Ordinary Field Identity Monomials

This module establishes the finite-field multivariate polynomial vanishing principles and the
linear independence of degree-bounded ordered commutative monomials modulo the ordinary $T$-ideal
$\mathrm{Id}(F)$ of a finite field $F$, formalized under standard Lean axioms:

1. **Universal `< |F|`-bounded multivariate polynomial vanishing**: over any finite field `F` of
   cardinality $q = |F|$, any finitely supported linear combination of monomials
   $\prod_i v_i^{e_i}$ with all individual exponents $e_i < |F|$ that vanishes on all valuations
   $v$ has identically zero coefficients (`eq_zero_of_eval_finsupp_lt_card`,
   `coeff_eq_zero_of_sum_prod_pow_eq_zero`, `finsupp_eq_zero_of_eval_lt_card`, and
   `coeff_eq_zero_of_sum_fintype_prod_pow_eq_zero`).
2. **Non-unital positive powers, Frobenius identities, and ordered commutative monomials**:
   `nonUnitalPow`, `nonUnitalListProd`, `frob_sub_self_mem_ordinaryTIdeal`, and
   `orderedCommMonomial` in `NonUnitalFreeAlgebra R ℕ`.
3. **Linear independence of $< |F|$-bounded ordered monomials modulo $\mathrm{Id}(F)$**:
   `BoundedNonemptyExp`, `boundedExpMonomial`, `fieldIdentityMonomialSet`, their canonical
   bijection `boundedExpEquivFieldIdentityMonomialSet`, linear independence modulo
   `NonUnitalAlgebra.ordinaryTIdeal F F ℕ`
   (`linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal` and
   `linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal`), quotient injectivity
   `injOn_mkQ_fieldIdentityMonomialSet`, span disjointness
   `disjoint_span_fieldIdentityMonomialSet_ordinaryTIdeal`, and a concrete sanity witness over
   `ZMod 2`.

## Main declarations

- `Papers.arxiv_2105_03359.eq_zero_of_eval_finsupp_lt_card`
- `Papers.arxiv_2105_03359.coeff_eq_zero_of_sum_prod_pow_eq_zero`
- `Papers.arxiv_2105_03359.finsupp_eq_zero_of_eval_lt_card`
- `Papers.arxiv_2105_03359.coeff_eq_zero_of_sum_fintype_prod_pow_eq_zero`
- `Papers.arxiv_2105_03359.nonUnitalPow`, `Papers.arxiv_2105_03359.nonUnitalListProd`,
  `Papers.arxiv_2105_03359.frob_sub_self_mem_ordinaryTIdeal`,
  `Papers.arxiv_2105_03359.orderedCommMonomial`
- `Papers.arxiv_2105_03359.BoundedNonemptyExp`,
  `Papers.arxiv_2105_03359.boundedExpMonomial`,
  `Papers.arxiv_2105_03359.fieldIdentityMonomialSet`,
  `Papers.arxiv_2105_03359.boundedExpEquivFieldIdentityMonomialSet`
- `Papers.arxiv_2105_03359.linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal`,
  `Papers.arxiv_2105_03359.linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal`,
  `Papers.arxiv_2105_03359.injOn_mkQ_fieldIdentityMonomialSet`,
  `Papers.arxiv_2105_03359.disjoint_span_fieldIdentityMonomialSet_ordinaryTIdeal`,
  `Papers.arxiv_2105_03359.eq_zero_of_mem_span_fieldIdentityMonomialSet_of_mem_ordinaryTIdeal`
- `Papers.arxiv_2105_03359.zmod2_fieldIdentity_sanity`

## Source correspondence

- Lines 203–205 (`artigoversaofinalarkiv.tex`): finite-field
  identity $a^q = a$ and membership $x^q - x \in \mathrm{Id}(F)$
  (`frob_sub_self_mem_ordinaryTIdeal`).
- Lemma 1.4, lines 206–212
  (`artigoversaofinalarkiv.tex`): linear independence of the
  ordered monomials $x_{i_1}^{r_1} \cdots x_{i_m}^{r_m}$ ($i_1 < \dots < i_m$,
  $1 \le r_1, \dots, r_m < q$, $m \ge 1$) modulo $\mathrm{Id}(F)$
  (`linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal`,
  `linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Universal `< |F|`-bounded multivariate polynomial vanishing over finite fields -/

/-- Universe-polymorphic wrapper around `MvPolynomial.eq_zero_of_eval_eq_zero`: over a finite field
`F` and any finite variable index type `σ` (in an arbitrary universe), a polynomial in
`MvPolynomial.restrictDegree σ F (Fintype.card F - 1)` that evaluates to `0` everywhere is `0`. -/
private theorem mvPolynomial_eq_zero_of_eval_eq_zero.{u, v}
    {F : Type u} {σ : Type v} [Field F] [Fintype F] [Finite σ]
    (p : MvPolynomial σ F) (heval : ∀ v : σ → F, MvPolynomial.eval v p = 0)
    (hp : p ∈ MvPolynomial.restrictDegree σ F (Fintype.card F - 1)) :
    p = 0 := by
  cases nonempty_fintype σ
  let τ : Type u := ULift.{u} (Fin (Fintype.card σ))
  let e : σ ≃ τ := (Fintype.equivFin σ).trans Equiv.ulift.symm
  let q : MvPolynomial τ F := MvPolynomial.rename e p
  have hq_deg : q ∈ MvPolynomial.restrictDegree τ F (Fintype.card F - 1) := by
    rw [MvPolynomial.mem_restrictDegree] at hp ⊢
    intro d hd t
    have hd_sub : d ∈ p.support.image (Finsupp.mapDomain e) :=
      MvPolynomial.support_rename_of_injective (R := F) e.injective ▸ hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd_sub
    have heq : (Finsupp.mapDomain e s) t = s (e.symm t) := by
      conv_lhs => rw [← e.apply_symm_apply t]
      exact Finsupp.mapDomain_apply_of_injective e.injective s (e.symm t)
    rw [heq]
    exact hp s hs (e.symm t)
  have hq_eval : ∀ w : τ → F, MvPolynomial.eval w q = 0 := fun w ↦ by
    rw [show q = MvPolynomial.rename e p from rfl, MvPolynomial.eval_rename]
    exact heval (w ∘ e)
  have hq_zero : q = 0 := MvPolynomial.eq_zero_of_eval_eq_zero τ F q hq_eval hq_deg
  exact (MvPolynomial.rename_eq_zero_iff_of_injective p e.injective).mp hq_zero

/-- Over a finite field `F` and a finite variable index type `σ`, any finitely supported family of
monomial coefficients `c : (σ →₀ ℕ) →₀ F` whose support exponents are strictly bounded by
`Fintype.card F` in each variable and whose polynomial evaluation vanishes on every `v : σ → F` is
identically zero. -/
theorem eq_zero_of_eval_finsupp_lt_card {F σ : Type*} [Field F] [Fintype F] [Finite σ]
    (c : (σ →₀ ℕ) →₀ F)
    (hdeg : ∀ e ∈ c.support, ∀ s : σ, e s < Fintype.card F)
    (heval : ∀ v : σ → F, c.sum (fun e a ↦ a * e.prod (fun s k ↦ v s ^ k)) = 0) :
    c = 0 := by
  let p : MvPolynomial σ F := AddMonoidAlgebra.ofCoeff c
  have hp : p ∈ MvPolynomial.restrictDegree σ F (Fintype.card F - 1) := by
    rw [MvPolynomial.mem_restrictDegree]
    intro e he s
    have he' : e ∈ c.support := by simpa [p, ← MvPolynomial.finsupp_support_eq_support] using he
    exact Nat.le_sub_one_of_lt (hdeg e he' s)
  have hp_eval : ∀ v : σ → F, MvPolynomial.eval v p = 0 := heval
  exact AddMonoidAlgebra.ofCoeff_eq_zero.mp (mvPolynomial_eq_zero_of_eval_eq_zero p hp_eval hp)

/-- Over a finite field `F` and an arbitrary (possibly infinite) variable index type `ι`, if a
finite sum $\sum_{e \in S} \alpha(e) \prod_i v(i)^{e(i)}$ with individual exponents strictly less
than `Fintype.card F` vanishes for every valuation `v : ι → F`, then every coefficient `α e` for
`e ∈ S` vanishes. -/
theorem coeff_eq_zero_of_sum_prod_pow_eq_zero {F ι : Type*} [Field F] [Fintype F]
    {S : Finset (ι →₀ ℕ)} (α : (ι →₀ ℕ) → F)
    (hdeg : ∀ e ∈ S, ∀ i : ι, e i < Fintype.card F)
    (heval : ∀ v : ι → F, ∑ e ∈ S, α e * e.prod (fun i k ↦ v i ^ k) = 0) :
    ∀ e ∈ S, α e = 0 := by
  classical
  let U : Finset ι := S.biUnion Finsupp.support
  let res : (ι →₀ ℕ) → (↥U →₀ ℕ) := fun e ↦ Finsupp.equivFunOnFinite.symm fun s ↦ e s.1
  have hres_apply : ∀ (e : ι →₀ ℕ) (s : ↥U), res e s = e s.1 := fun e s ↦ by simp [res]
  have hres_inj : Set.InjOn res ↑S := by
    intro e₁ he₁ e₂ he₂ h12
    ext i
    by_cases hi : i ∈ U
    · simpa [hres_apply] using DFunLike.congr_fun h12 ⟨i, hi⟩
    · have h1 : i ∉ e₁.support := fun hmem ↦ hi (Finset.mem_biUnion.mpr ⟨e₁, he₁, hmem⟩)
      have h2 : i ∉ e₂.support := fun hmem ↦ hi (Finset.mem_biUnion.mpr ⟨e₂, he₂, hmem⟩)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  let p : MvPolynomial (↥U) F := ∑ e ∈ S, MvPolynomial.monomial (res e) (α e)
  have hp_deg : p ∈ MvPolynomial.restrictDegree (↥U) F (Fintype.card F - 1) := by
    refine Submodule.sum_mem _ fun e he ↦ ?_
    rw [MvPolynomial.mem_restrictDegree]
    intro d hd s
    have hd_eq : d = res e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    rw [hd_eq, hres_apply]
    exact Nat.le_sub_one_of_lt (hdeg e he s.1)
  have hp_eval : ∀ w : ↥U → F, MvPolynomial.eval w p = 0 := fun w ↦ by
    let v : ι → F := fun i ↦ if hi : i ∈ U then w ⟨i, hi⟩ else 0
    rw [map_sum]
    have hsum :
        (∑ e ∈ S, MvPolynomial.eval w (MvPolynomial.monomial (res e) (α e))) =
          ∑ e ∈ S, α e * e.prod (fun i k ↦ v i ^ k) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [MvPolynomial.eval_monomial]
      congr 1
      refine Finset.prod_bij (fun (s : ↥U) _ ↦ s.1) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finsupp.mem_support_iff, hres_apply] at hs
        exact Finsupp.mem_support_iff.mpr hs
      · intro s₁ _ s₂ _ hval
        exact Subtype.ext hval
      · intro i hi
        have hiU : i ∈ U := Finset.mem_biUnion.mpr ⟨e, he, hi⟩
        refine ⟨⟨i, hiU⟩, ?_, rfl⟩
        rw [Finsupp.mem_support_iff, hres_apply]
        exact Finsupp.mem_support_iff.mp hi
      · intro s _
        simp [v, s.2, hres_apply]
    rw [hsum]
    exact heval v
  have hp_zero : p = 0 := mvPolynomial_eq_zero_of_eval_eq_zero p hp_eval hp_deg
  intro e₀ he₀
  have hcoeff : p.coeff (res e₀) = α e₀ := by
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e he hne
      have hres_ne : res e ≠ res e₀ := fun hEq ↦ hne (hres_inj he he₀ hEq)
      simp [MvPolynomial.coeff_monomial, hres_ne]
    · intro hnot
      exact absurd he₀ hnot
  rw [← hcoeff, hp_zero]
  simp

/-- Over a finite field `F` and an arbitrary index type `ι`, any finitely supported family of
monomial coefficients `c : (ι →₀ ℕ) →₀ F` with exponents `< Fintype.card F` whose evaluation
vanishes everywhere is zero. -/
theorem finsupp_eq_zero_of_eval_lt_card {F ι : Type*} [Field F] [Fintype F]
    (c : (ι →₀ ℕ) →₀ F)
    (hdeg : ∀ e ∈ c.support, ∀ i : ι, e i < Fintype.card F)
    (heval : ∀ v : ι → F, c.sum (fun e a ↦ a * e.prod (fun i k ↦ v i ^ k)) = 0) :
    c = 0 := by
  ext e
  by_cases he : e ∈ c.support
  · exact coeff_eq_zero_of_sum_prod_pow_eq_zero c hdeg heval e he
  · exact Finsupp.notMem_support_iff.mp he

/-- Finite-tuple form of `< |F|`-bounded polynomial vanishing: over a finite field `F` and a
`Fintype` index set `σ`, if $\sum_{e \in S} \alpha(e) \prod_{s : \sigma} v(s)^{e(s)} = 0$ for all
`v : σ → F` and every `e ∈ S` satisfies `e s < Fintype.card F`, then `α e = 0` for all `e ∈ S`. -/
theorem coeff_eq_zero_of_sum_fintype_prod_pow_eq_zero {F σ : Type*} [Field F] [Fintype F]
    [Fintype σ] {S : Finset (σ → ℕ)} (α : (σ → ℕ) → F)
    (hdeg : ∀ e ∈ S, ∀ s : σ, e s < Fintype.card F)
    (heval : ∀ v : σ → F, ∑ e ∈ S, α e * ∏ s : σ, v s ^ e s = 0) :
    ∀ e ∈ S, α e = 0 := by
  let emb : (σ → ℕ) ↪ (σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  let S' : Finset (σ →₀ ℕ) := S.map emb
  let α' : (σ →₀ ℕ) → F := fun d ↦ α d
  have hdeg' : ∀ d ∈ S', ∀ s : σ, d s < Fintype.card F := by
    intro d hd s
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hd
    exact hdeg e he s
  have heval' : ∀ v : σ → F, ∑ d ∈ S', α' d * d.prod (fun s k ↦ v s ^ k) = 0 := fun v ↦ by
    rw [Finset.sum_map]
    have hcongr :
        (∑ e ∈ S, α' (emb e) * (emb e).prod (fun s k ↦ v s ^ k)) =
          ∑ e ∈ S, α e * ∏ s : σ, v s ^ e s := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hprod : (emb e).prod (fun s k ↦ v s ^ k) = ∏ s : σ, v s ^ e s := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
      rw [hprod]
      rfl
    rw [hcongr]
    exact heval v
  intro e he
  exact coeff_eq_zero_of_sum_prod_pow_eq_zero α' hdeg' heval' (emb e) (Finset.mem_map_of_mem emb he)

/-! ### 2. Non-unital positive powers, Frobenius identities, and ordered commutative monomials -/

/-- Positive integer power $a^r$ (`1 ≤ r`) in a non-unital semiring `A`, with `nonUnitalPow a 0 = 0`
and `nonUnitalPow a (r + 1) = nonUnitalPow a r * a` for `1 ≤ r`. -/
def nonUnitalPow {A : Type*} [NonUnitalSemiring A] (a : A) : ℕ → A
  | 0 => 0
  | 1 => a
  | n + 2 => nonUnitalPow a (n + 1) * a

@[simp, grind =]
theorem nonUnitalPow_zero {A : Type*} [NonUnitalSemiring A] (a : A) :
    nonUnitalPow a 0 = 0 := rfl

@[simp, grind =]
theorem nonUnitalPow_one {A : Type*} [NonUnitalSemiring A] (a : A) :
    nonUnitalPow a 1 = a := rfl

@[simp, grind =]
theorem nonUnitalPow_two {A : Type*} [NonUnitalSemiring A] (a : A) :
    nonUnitalPow a 2 = a * a := rfl

/-- Step recursion `nonUnitalPow a (r + 1) = nonUnitalPow a r * a` for `0 < r`. -/
theorem nonUnitalPow_succ_of_pos {A : Type*} [NonUnitalSemiring A] (a : A) {r : ℕ} (hr : 0 < r) :
    nonUnitalPow a (r + 1) = nonUnitalPow a r * a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rfl

/-- Every non-unital algebra homomorphism preserves `nonUnitalPow` for all `r : ℕ`. -/
@[simp, grind =]
theorem map_nonUnitalPow {R A B : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A]
    [NonUnitalSemiring B] [Module R B]
    (φ : A →ₙₐ[R] B) (a : A) (r : ℕ) :
    φ (nonUnitalPow a r) = nonUnitalPow (φ a) r := by
  induction r with
  | zero => exact map_zero φ
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change φ (nonUnitalPow a (m + 1) * a) = nonUnitalPow (φ a) (m + 1) * φ a
      rw [map_mul, ih]

/-- In a unital semiring `A`, `nonUnitalPow a r` coincides with `a ^ r` for every `0 < r`. -/
theorem nonUnitalPow_eq_pow {A : Type*} [Semiring A] (a : A) {r : ℕ} (hr : 0 < r) :
    nonUnitalPow a r = a ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  clear hr
  induction k with
  | zero => simp
  | succ m ih =>
    change nonUnitalPow a (m + 1) * a = a ^ (m + 1 + 1)
    rw [ih, ← pow_succ]

/-- Over a finite field `F` of cardinality $q = |F|$, the Frobenius binomial $x^q - x$ belongs to
the ordinary $T$-ideal `NonUnitalAlgebra.ordinaryTIdeal F F X` for every generator `x : X`. -/
theorem frob_sub_self_mem_ordinaryTIdeal (F : Type*) [Field F] [Fintype F] {X : Type*} (x : X) :
    nonUnitalPow (NonUnitalFreeAlgebra.of (R := F) x) (Fintype.card F) -
        NonUnitalFreeAlgebra.of (R := F) x ∈
      NonUnitalAlgebra.ordinaryTIdeal F F X := by
  rw [NonUnitalAlgebra.mem_ordinaryTIdeal_iff, NonUnitalAlgebra.satisfiesPoly_iff]
  intro v
  rw [map_sub, map_nonUnitalPow, NonUnitalFreeAlgebra.eval_of,
    nonUnitalPow_eq_pow (v x) Fintype.card_pos, FiniteField.pow_card, sub_self]

/-- Non-unital product of a list of elements in a `NonUnitalSemiring`, equal to `0` on the empty
list and right-associated product on nonempty lists. -/
def nonUnitalListProd {A : Type*} [NonUnitalSemiring A] : List A → A
  | [] => 0
  | [a] => a
  | a :: b :: as => a * nonUnitalListProd (b :: as)

@[simp, grind =]
theorem nonUnitalListProd_nil {A : Type*} [NonUnitalSemiring A] :
    nonUnitalListProd ([] : List A) = 0 := rfl

@[simp, grind =]
theorem nonUnitalListProd_singleton {A : Type*} [NonUnitalSemiring A] (a : A) :
    nonUnitalListProd [a] = a := rfl

@[simp, grind =]
theorem nonUnitalListProd_cons_cons {A : Type*} [NonUnitalSemiring A] (a b : A) (as : List A) :
    nonUnitalListProd (a :: b :: as) = a * nonUnitalListProd (b :: as) := rfl

/-- Splitting off the head of a nonempty tail in `nonUnitalListProd`. -/
theorem nonUnitalListProd_cons_of_ne_nil {A : Type*} [NonUnitalSemiring A]
    (a : A) {bs : List A} (hbs : bs ≠ []) :
    nonUnitalListProd (a :: bs) = a * nonUnitalListProd bs := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b as => rfl

/-- Every non-unital algebra homomorphism preserves `nonUnitalListProd`. -/
@[simp, grind =]
theorem map_nonUnitalListProd {R A B : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A]
    [NonUnitalSemiring B] [Module R B]
    (φ : A →ₙₐ[R] B) (us : List A) :
    φ (nonUnitalListProd us) = nonUnitalListProd (us.map φ) := by
  match us with
  | [] => exact map_zero φ
  | [a] => rfl
  | a :: b :: as =>
    simp only [nonUnitalListProd_cons_cons, List.map_cons, map_mul,
      map_nonUnitalListProd φ (b :: as)]

/-- In a unital semiring `A`, `nonUnitalListProd us` agrees with `us.prod` on every nonempty list
`us`. -/
theorem nonUnitalListProd_eq_prod {A : Type*} [Semiring A] {us : List A} (hus : us ≠ []) :
    nonUnitalListProd us = us.prod := by
  match us with
  | [] => exact absurd rfl hus
  | [a] => simp
  | a :: b :: as =>
    rw [nonUnitalListProd_cons_cons, List.prod_cons,
      nonUnitalListProd_eq_prod (List.cons_ne_nil b as)]

/-- The ordered non-unital monomial $x_{i_1}^{r_1} \cdots x_{i_m}^{r_m}$ in
`NonUnitalFreeAlgebra R ℕ` formed from variable indices `is : List ℕ` and exponents `rs : List ℕ`.
-/
noncomputable def orderedCommMonomial (R : Type*) [CommSemiring R]
    (is rs : List ℕ) : NonUnitalFreeAlgebra R ℕ :=
  nonUnitalListProd
    (List.zipWith (fun i r ↦ nonUnitalPow (NonUnitalFreeAlgebra.of (R := R) i) r) is rs)

/-- Definitional formula for `orderedCommMonomial`. -/
theorem orderedCommMonomial_def (R : Type*) [CommSemiring R] (is rs : List ℕ) :
    orderedCommMonomial R is rs =
      nonUnitalListProd
        (List.zipWith (fun i r ↦ nonUnitalPow (NonUnitalFreeAlgebra.of (R := R) i) r) is rs) :=
  rfl

@[simp, grind =]
theorem orderedCommMonomial_nil_left (R : Type*) [CommSemiring R] (rs : List ℕ) :
    orderedCommMonomial R [] rs = 0 := rfl

@[simp, grind =]
theorem orderedCommMonomial_nil_right (R : Type*) [CommSemiring R] (is : List ℕ) :
    orderedCommMonomial R is [] = 0 := by
  simp [orderedCommMonomial_def]

@[simp, grind =]
theorem orderedCommMonomial_singleton (R : Type*) [CommSemiring R] (i r : ℕ) :
    orderedCommMonomial R [i] [r] = nonUnitalPow (NonUnitalFreeAlgebra.of (R := R) i) r := rfl

private theorem map_eval_zipWith_nonUnitalPow {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (v : ℕ → A) :
    ∀ (is rs : List ℕ), is.length = rs.length → (∀ r ∈ rs, 1 ≤ r) →
      (List.zipWith (fun i r ↦ nonUnitalPow (NonUnitalFreeAlgebra.of (R := R) i) r) is rs).map
          (NonUnitalFreeAlgebra.eval v) =
        List.zipWith (fun i r ↦ v i ^ r) is rs
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | i :: is', r :: rs', hlen, hpos => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hr : 0 < r := hpos r List.mem_cons_self
    have hrs' : ∀ s ∈ rs', 1 ≤ s := fun s hs ↦ hpos s (List.mem_cons_of_mem r hs)
    simp only [List.zipWith_cons_cons, List.map_cons, map_nonUnitalPow,
      NonUnitalFreeAlgebra.eval_of, nonUnitalPow_eq_pow (v i) hr,
      map_eval_zipWith_nonUnitalPow v is' rs' hlen hrs']

/-- Evaluating `orderedCommMonomial R is rs` in any unital `R`-algebra `A` on a nonempty pair of
equal-length lists with positive exponents `rs` yields $\prod_k v(i_k)^{r_k}$. -/
theorem eval_orderedCommMonomial {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (v : ℕ → A) {is rs : List ℕ} (hne : is ≠ []) (hlen : is.length = rs.length)
    (hpos : ∀ r ∈ rs, 1 ≤ r) :
    NonUnitalFreeAlgebra.eval v (orderedCommMonomial R is rs) =
      (List.zipWith (fun i r ↦ v i ^ r) is rs).prod := by
  rw [orderedCommMonomial_def, map_nonUnitalListProd,
    map_eval_zipWith_nonUnitalPow v is rs hlen hpos]
  have hzip_ne : List.zipWith (fun i r ↦ v i ^ r) is rs ≠ [] := by
    intro hemp
    have h0 := congrArg List.length hemp
    rw [List.length_zipWith, ← hlen, min_self] at h0
    exact hne (List.length_eq_zero_iff.mp h0)
  exact nonUnitalListProd_eq_prod hzip_ne

/-! ### 3. Bounded nonempty exponents and linear independence modulo $\mathrm{Id}(F)$ -/

/-- Nonzero finitely supported exponent vectors `e : ℕ →₀ ℕ` with every coordinate strictly bounded
by `q`. -/
abbrev BoundedNonemptyExp (q : ℕ) : Type :=
  {e : ℕ →₀ ℕ // e ≠ 0 ∧ ∀ i : ℕ, e i < q}

/-- Every `e : BoundedNonemptyExp q` is nonzero as a `Finsupp`. -/
theorem BoundedNonemptyExp.ne_zero {q : ℕ} (e : BoundedNonemptyExp q) : e.1 ≠ 0 :=
  e.2.1

/-- Every coordinate of `e : BoundedNonemptyExp q` is strictly less than `q`. -/
theorem BoundedNonemptyExp.apply_lt {q : ℕ} (e : BoundedNonemptyExp q) (i : ℕ) : e.1 i < q :=
  e.2.2 i

/-- The canonical ascending non-unital monomial in `NonUnitalFreeAlgebra R ℕ` attached to a bounded
nonempty exponent vector `e : BoundedNonemptyExp q`, multiplying $x_i^{e(i)}$ over the sorted
support `e.1.support.sort (· ≤ ·)`. -/
noncomputable def boundedExpMonomial (R : Type*) [CommSemiring R] {q : ℕ}
    (e : BoundedNonemptyExp q) : NonUnitalFreeAlgebra R ℕ :=
  orderedCommMonomial R (e.1.support.sort (· ≤ ·)) ((e.1.support.sort (· ≤ ·)).map e.1)

/-- Definitional formula for `boundedExpMonomial`. -/
theorem boundedExpMonomial_def (R : Type*) [CommSemiring R] {q : ℕ} (e : BoundedNonemptyExp q) :
    boundedExpMonomial R e =
      orderedCommMonomial R (e.1.support.sort (· ≤ ·)) ((e.1.support.sort (· ≤ ·)).map e.1) :=
  rfl

private theorem zipWith_map_right {α β γ : Type*} (f : α → β → γ) (g : α → β) :
    ∀ l : List α, List.zipWith f l (l.map g) = l.map (fun a ↦ f a (g a))
  | [] => rfl
  | a :: as => by simp [zipWith_map_right f g as]

/-- Evaluating `boundedExpMonomial R e` in any commutative unital `R`-algebra `A` at `v : ℕ → A`
yields `e.1.prod (fun i k ↦ v i ^ k)`. -/
@[simp, grind =]
theorem eval_boundedExpMonomial {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {q : ℕ} (e : BoundedNonemptyExp q) (v : ℕ → A) :
    NonUnitalFreeAlgebra.eval v (boundedExpMonomial R e) = e.1.prod (fun i k ↦ v i ^ k) := by
  let is : List ℕ := e.1.support.sort (· ≤ ·)
  have hne : is ≠ [] := by
    intro hemp
    have hcard : e.1.support.card = 0 := by
      simpa [is, Finset.length_sort] using congrArg List.length hemp
    exact e.ne_zero (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hcard))
  have hpos : ∀ r ∈ is.map e.1, 1 ≤ r := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hisupp : i ∈ e.1.support := (Finset.mem_sort (· ≤ ·)).mp hi
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hisupp)
  rw [boundedExpMonomial_def, eval_orderedCommMonomial v hne (List.length_map _).symm hpos,
    zipWith_map_right]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- The set of all non-unital ordered monomials $x_{i_1}^{r_1} \cdots x_{i_m}^{r_m} \in
F\langle X\rangle_+$ with $m \ge 1$, strictly increasing variable indices $i_1 < \dots < i_m$, and
exponents $1 \le r_1, \dots, r_m < |F|$. -/
def fieldIdentityMonomialSet (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F ℕ) :=
  {f | ∃ (is rs : List ℕ),
    is ≠ [] ∧
    is.length = rs.length ∧
    is.Pairwise (· < ·) ∧
    (∀ r ∈ rs, 1 ≤ r ∧ r < Fintype.card F) ∧
    f = orderedCommMonomial F is rs}

/-- Definitional formula for `fieldIdentityMonomialSet`. -/
theorem fieldIdentityMonomialSet_def (F : Type*) [Field F] [Fintype F] :
    fieldIdentityMonomialSet F =
      {f | ∃ (is rs : List ℕ),
        is ≠ [] ∧
        is.length = rs.length ∧
        is.Pairwise (· < ·) ∧
        (∀ r ∈ rs, 1 ≤ r ∧ r < Fintype.card F) ∧
        f = orderedCommMonomial F is rs} :=
  rfl

@[simp, grind =]
theorem mem_fieldIdentityMonomialSet_iff {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ fieldIdentityMonomialSet F ↔
      ∃ (is rs : List ℕ),
        is ≠ [] ∧
        is.length = rs.length ∧
        is.Pairwise (· < ·) ∧
        (∀ r ∈ rs, 1 ≤ r ∧ r < Fintype.card F) ∧
        f = orderedCommMonomial F is rs :=
  Iff.rfl

/-- Equivalent `Fin m`-tuple characterization of `fieldIdentityMonomialSet F`: monomials
$x_{i_1}^{r_1} \cdots x_{i_m}^{r_m}$ with $m \ge 1$, `StrictMono idx`, and
$1 \le r_k < |F|$ for all $k : \mathrm{Fin}\, m$. -/
theorem mem_fieldIdentityMonomialSet_iff_fin {F : Type*} [Field F] [Fintype F]
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ fieldIdentityMonomialSet F ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (idx exp : Fin m → ℕ),
        StrictMono idx ∧
        (∀ k : Fin m, 1 ≤ exp k ∧ exp k < Fintype.card F) ∧
        f = orderedCommMonomial F (List.ofFn idx) (List.ofFn exp) := by
  rw [mem_fieldIdentityMonomialSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨is, rs, hne, hlen, hinc, hbnd, rfl⟩
    let m := is.length
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (List.length_eq_zero_iff.mp h0)
    let idx : Fin m → ℕ := fun k ↦ is[k.1]
    let exp : Fin m → ℕ := fun k ↦ rs[k.1]'(hlen ▸ k.2)
    have his_eq : List.ofFn idx = is := List.ofFn_getElem
    have hrs_eq : List.ofFn exp = rs := by
      apply List.ext_getElem (by simp [m, hlen])
      intro k hk₁ hk₂
      simp [exp]
    refine ⟨m, hm, idx, exp, ?_, ?_, by rw [his_eq, hrs_eq]⟩
    · intro a b hab
      exact (List.pairwise_iff_getElem.mp hinc) a.1 b.1 a.2 b.2 hab
    · intro k
      exact hbnd (exp k) (List.getElem_mem (hlen ▸ k.2))
  · rintro ⟨m, hm, idx, exp, hstrict, hbnd, rfl⟩
    refine ⟨List.ofFn idx, List.ofFn exp, ?_, by simp, List.pairwise_ofFn.mpr hstrict, ?_, rfl⟩
    · intro hemp
      have h0 := congrArg List.length hemp
      simp only [List.length_ofFn, List.length_nil] at h0
      omega
    · intro r hr
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
      exact hbnd k

/-- Every `boundedExpMonomial F e` belongs to `fieldIdentityMonomialSet F`. -/
theorem boundedExpMonomial_mem_fieldIdentityMonomialSet {F : Type*} [Field F] [Fintype F]
    (e : BoundedNonemptyExp (Fintype.card F)) :
    boundedExpMonomial F e ∈ fieldIdentityMonomialSet F := by
  let is : List ℕ := e.1.support.sort (· ≤ ·)
  refine ⟨is, is.map e.1, ?_, (List.length_map _).symm,
    (Finset.sortedLT_sort e.1.support).pairwise, ?_, rfl⟩
  · intro hemp
    have hcard : e.1.support.card = 0 := by
      simpa [is, Finset.length_sort] using congrArg List.length hemp
    exact e.ne_zero (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hcard))
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have hisupp : i ∈ e.1.support := (Finset.mem_sort (· ≤ ·)).mp hi
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hisupp), e.apply_lt i⟩

private noncomputable def finsuppOfLists : List ℕ → List ℕ → (ℕ →₀ ℕ)
  | [], _ => 0
  | _, [] => 0
  | i :: is, r :: rs => Finsupp.single i r + finsuppOfLists is rs

private theorem finsuppOfLists_apply_not_mem {j : ℕ} :
    ∀ {is rs : List ℕ}, j ∉ is → finsuppOfLists is rs j = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | i :: is, r :: rs, hj => by
    have hji : j ≠ i := fun hEq ↦ hj (hEq ▸ List.mem_cons_self)
    have hjis : j ∉ is := fun hmem ↦ hj (List.mem_cons_of_mem i hmem)
    simp [finsuppOfLists, Finsupp.single_eq_of_ne hji, finsuppOfLists_apply_not_mem hjis]

private theorem map_finsuppOfLists :
    ∀ {is rs : List ℕ}, is.Nodup → is.length = rs.length → is.map (finsuppOfLists is rs) = rs
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | i :: is, r :: rs, hnodup, hlen => by
    obtain ⟨hi, hnodup'⟩ := List.nodup_cons.mp hnodup
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · simp [finsuppOfLists, finsuppOfLists_apply_not_mem hi]
    · have hcongr : is.map (finsuppOfLists (i :: is) (r :: rs)) = is.map (finsuppOfLists is rs) :=
        List.map_congr_left fun j hj ↦ by
          have hji : j ≠ i := fun hEq ↦ hi (hEq ▸ hj)
          simp [finsuppOfLists, Finsupp.single_eq_of_ne hji]
      rw [hcongr, map_finsuppOfLists hnodup' hlen]

private theorem support_finsuppOfLists {is rs : List ℕ} (hnodup : is.Nodup)
    (hlen : is.length = rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (finsuppOfLists is rs).support = is.toFinset := by
  ext j
  simp only [Finsupp.mem_support_iff, List.mem_toFinset]
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hnot
    exact hj (finsuppOfLists_apply_not_mem hnot)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have hmap := map_finsuppOfLists hnodup hlen
    have hval : finsuppOfLists is rs is[k] = rs[k]'(hlen ▸ hk) := by
      have hget := congrArg (fun l : List ℕ ↦ l[k]?) hmap
      simpa [hk, hlen ▸ hk] using hget
    rw [hval]
    have hrs_mem : rs[k]'(hlen ▸ hk) ∈ rs := List.getElem_mem (hlen ▸ hk)
    exact Nat.ne_of_gt (hpos _ hrs_mem)

/-- The range of `boundedExpMonomial F` on `BoundedNonemptyExp (Fintype.card F)` is precisely
`fieldIdentityMonomialSet F`. -/
@[simp]
theorem range_boundedExpMonomial (F : Type*) [Field F] [Fintype F] :
    Set.range (boundedExpMonomial F : BoundedNonemptyExp (Fintype.card F) → _) =
      fieldIdentityMonomialSet F := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩
    exact boundedExpMonomial_mem_fieldIdentityMonomialSet e
  · rintro ⟨is, rs, hne, hlen, hinc, hbnd, rfl⟩
    have hnodup : is.Nodup := hinc.imp ne_of_lt
    have hle : is.Pairwise (· ≤ ·) := hinc.imp le_of_lt
    have hpos : ∀ r ∈ rs, 1 ≤ r := fun r hr ↦ (hbnd r hr).1
    let e₀ : ℕ →₀ ℕ := finsuppOfLists is rs
    have hsupp : e₀.support = is.toFinset := support_finsuppOfLists hnodup hlen hpos
    have hsort : e₀.support.sort (· ≤ ·) = is := by
      rw [hsupp]
      exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hle
    have hmap : is.map e₀ = rs := map_finsuppOfLists hnodup hlen
    have he₀_ne : e₀ ≠ 0 := by
      intro hz
      cases is with
      | nil => exact hne rfl
      | cons i₀ is' =>
        have hmem : i₀ ∈ e₀.support := hsupp.symm ▸ List.mem_toFinset.mpr List.mem_cons_self
        simp [hz] at hmem
    have he₀_lt : ∀ j : ℕ, e₀ j < Fintype.card F := fun j ↦ by
      by_cases hj : j ∈ is
      · have hmem : e₀ j ∈ rs := hmap ▸ List.mem_map_of_mem hj
        exact (hbnd (e₀ j) hmem).2
      · rw [show e₀ j = 0 from finsuppOfLists_apply_not_mem hj]
        exact Fintype.card_pos
    refine ⟨⟨e₀, he₀_ne, he₀_lt⟩, ?_⟩
    rw [boundedExpMonomial_def]
    simp only [hsort, hmap]

/-- Over a finite field `F`, the family `boundedExpMonomial F` indexed by
`BoundedNonemptyExp (Fintype.card F)` is `F`-linearly independent modulo the ordinary $T$-ideal
`NonUnitalAlgebra.ordinaryTIdeal F F ℕ`. -/
theorem linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal
    (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((NonUnitalAlgebra.ordinaryTIdeal F F ℕ).mkQ ∘
        (boundedExpMonomial F : BoundedNonemptyExp (Fintype.card F) → _)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  have hmk :
      (NonUnitalAlgebra.ordinaryTIdeal F F ℕ).mkQ
          (∑ e ∈ s, g e • boundedExpMonomial F e) = 0 := by
    simpa [map_sum, map_smul] using hg
  have hsat : NonUnitalAlgebra.SatisfiesPoly F F (∑ e ∈ s, g e • boundedExpMonomial F e) := by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      NonUnitalAlgebra.mem_ordinaryTIdeal_iff] at hmk
  let emb : BoundedNonemptyExp (Fintype.card F) ↪ (ℕ →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset (ℕ →₀ ℕ) := s.map emb
  let α : (ℕ →₀ ℕ) → F := fun d ↦
    if hd : d ≠ 0 ∧ ∀ i : ℕ, d i < Fintype.card F then g ⟨d, hd⟩ else 0
  have hdeg : ∀ d ∈ S, ∀ i : ℕ, d i < Fintype.card F := by
    intro d hd i
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hd
    exact e.apply_lt i
  have heval : ∀ v : ℕ → F, ∑ d ∈ S, α d * d.prod (fun i k ↦ v i ^ k) = 0 := fun v ↦ by
    rw [Finset.sum_map]
    have hsum :
        (∑ e ∈ s, α (emb e) * (emb e).prod (fun i k ↦ v i ^ k)) =
          NonUnitalFreeAlgebra.eval v (∑ e ∈ s, g e • boundedExpMonomial F e) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [α, emb, e.2]
    rw [hsum]
    exact hsat v
  intro e he
  have hzero :=
    coeff_eq_zero_of_sum_prod_pow_eq_zero α hdeg heval (emb e) (Finset.mem_map_of_mem emb he)
  simpa [α, emb, e.2] using hzero

/-- Over a finite field `F`, `boundedExpMonomial F` is injective on
`BoundedNonemptyExp (Fintype.card F)`. -/
theorem boundedExpMonomial_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (boundedExpMonomial F : BoundedNonemptyExp (Fintype.card F) → _) :=
  Function.Injective.of_comp (linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal F).injective

/-- Canonical bijection between `BoundedNonemptyExp (Fintype.card F)` and
`fieldIdentityMonomialSet F` induced by `boundedExpMonomial F`. -/
noncomputable def boundedExpEquivFieldIdentityMonomialSet (F : Type*) [Field F] [Fintype F] :
    BoundedNonemptyExp (Fintype.card F) ≃ fieldIdentityMonomialSet F :=
  (Equiv.ofInjective _ (boundedExpMonomial_injective F)).trans
    (Set.equivOfEq (range_boundedExpMonomial F))

@[simp, grind =]
theorem coe_boundedExpEquivFieldIdentityMonomialSet_apply {F : Type*} [Field F] [Fintype F]
    (e : BoundedNonemptyExp (Fintype.card F)) :
    (boundedExpEquivFieldIdentityMonomialSet F e : NonUnitalFreeAlgebra F ℕ) =
      boundedExpMonomial F e := by
  simp [boundedExpEquivFieldIdentityMonomialSet]

/-- Over a finite field `F` of cardinality $q = |F|$, the set `fieldIdentityMonomialSet F` of all
ordered monomials $x_{i_1}^{r_1} \cdots x_{i_m}^{r_m}$ ($m \ge 1$, $i_1 < \dots < i_m$,
$1 \le r_1, \dots, r_m < q$) is `F`-linearly independent modulo the ordinary $T$-ideal
`NonUnitalAlgebra.ordinaryTIdeal F F ℕ`. -/
theorem linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal
    (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((NonUnitalAlgebra.ordinaryTIdeal F F ℕ).mkQ ∘ Subtype.val :
        fieldIdentityMonomialSet F → _) := by
  refine (linearIndependent_equiv' (boundedExpEquivFieldIdentityMonomialSet F) ?_).mp
    (linearIndependent_boundedExpMonomial_mod_ordinaryTIdeal F)
  ext e
  simp

/-- Distinct monomials in `fieldIdentityMonomialSet F` remain distinct modulo
`NonUnitalAlgebra.ordinaryTIdeal F F ℕ`. -/
theorem injOn_mkQ_fieldIdentityMonomialSet (F : Type*) [Field F] [Fintype F] :
    Set.InjOn (NonUnitalAlgebra.ordinaryTIdeal F F ℕ).mkQ (fieldIdentityMonomialSet F) :=
  Set.injOn_iff_injective.mpr
    (linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal F).injective

/-- The `F`-linear span of `fieldIdentityMonomialSet F` has trivial intersection with
`NonUnitalAlgebra.ordinaryTIdeal F F ℕ`. -/
theorem disjoint_span_fieldIdentityMonomialSet_ordinaryTIdeal
    (F : Type*) [Field F] [Fintype F] :
    Disjoint (Submodule.span F (fieldIdentityMonomialSet F))
      (NonUnitalAlgebra.ordinaryTIdeal F F ℕ) := by
  have hdisj :=
    Submodule.range_ker_disjoint
      (linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal F)
  rwa [Subtype.range_coe, Submodule.ker_mkQ] at hdisj

/-- Any linear combination of monomials from `fieldIdentityMonomialSet F` that is an ordinary
polynomial identity of the finite field `F` is identically zero in `NonUnitalFreeAlgebra F ℕ`. -/
theorem eq_zero_of_mem_span_fieldIdentityMonomialSet_of_mem_ordinaryTIdeal
    {F : Type*} [Field F] [Fintype F] {f : NonUnitalFreeAlgebra F ℕ}
    (hspan : f ∈ Submodule.span F (fieldIdentityMonomialSet F))
    (hid : f ∈ NonUnitalAlgebra.ordinaryTIdeal F F ℕ) :
    f = 0 :=
  (disjoint_span_fieldIdentityMonomialSet_ordinaryTIdeal F).le_bot ⟨hspan, hid⟩

/-! ### 4. Concrete sanity witness over `ZMod 2` -/

/-- Over `ZMod 2`, the quadratic binomial $x_0^2 - x_0$ belongs to the ordinary $T$-ideal
`NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ`. -/
theorem of_zero_sq_sub_of_zero_mem_ordinaryTIdeal_zmod2 :
    NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 0 -
        NonUnitalFreeAlgebra.of 0 ∈
      NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  simpa [hcard] using frob_sub_self_mem_ordinaryTIdeal (ZMod 2) (0 : ℕ)

/-- Over `ZMod 2`, the monomials $x_0$ and $x_0 x_1$ are linearly independent modulo
`NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ`. -/
theorem linearIndependent_of_zero_and_of_zero_mul_of_one_mod_ordinaryTIdeal_zmod2 :
    LinearIndependent (ZMod 2)
      ((NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ).mkQ ∘
        ![NonUnitalFreeAlgebra.of (R := ZMod 2) 0,
          NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 1]) := by
  have hmem0 : NonUnitalFreeAlgebra.of (R := ZMod 2) 0 ∈ fieldIdentityMonomialSet (ZMod 2) := by
    refine ⟨[0], [1], by simp, rfl, by simp, ?_, rfl⟩
    intro r hr
    rw [List.mem_singleton.mp hr, ZMod.card 2]
    omega
  have hmem01 :
      NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 1 ∈
        fieldIdentityMonomialSet (ZMod 2) := by
    refine ⟨[0, 1], [1, 1], by simp, rfl, by simp, ?_, rfl⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [ZMod.card 2]; omega
    · rw [List.mem_singleton.mp hr', ZMod.card 2]; omega
  let pair : Fin 2 → fieldIdentityMonomialSet (ZMod 2) :=
    ![⟨NonUnitalFreeAlgebra.of 0, hmem0⟩,
      ⟨NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 1, hmem01⟩]
  have hpair_inj : Function.Injective pair := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have heval :
          NonUnitalFreeAlgebra.eval (![(1 : ZMod 2), 0] ∘ fun n ↦ if n = 0 then (0 : Fin 2) else 1)
              (NonUnitalFreeAlgebra.of (R := ZMod 2) 0) =
            NonUnitalFreeAlgebra.eval
              (![(1 : ZMod 2), 0] ∘ fun n ↦ if n = 0 then (0 : Fin 2) else 1)
              (NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 1) :=
        congrArg (NonUnitalFreeAlgebra.eval _) (congrArg Subtype.val hij)
      simp at heval
    · exfalso
      have heval :
          NonUnitalFreeAlgebra.eval (![(1 : ZMod 2), 0] ∘ fun n ↦ if n = 0 then (0 : Fin 2) else 1)
              (NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 1) =
            NonUnitalFreeAlgebra.eval
              (![(1 : ZMod 2), 0] ∘ fun n ↦ if n = 0 then (0 : Fin 2) else 1)
              (NonUnitalFreeAlgebra.of (R := ZMod 2) 0) :=
        congrArg (NonUnitalFreeAlgebra.eval _) (congrArg Subtype.val hij)
      simp at heval
    · rfl
  have hli :=
    (linearIndependent_fieldIdentityMonomialSet_mod_ordinaryTIdeal (ZMod 2)).comp pair hpair_inj
  have hfun :
      ((NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ).mkQ ∘ Subtype.val) ∘ pair =
        (NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ).mkQ ∘
          ![NonUnitalFreeAlgebra.of (R := ZMod 2) 0,
            NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 1] := by
    ext i
    fin_cases i <;> rfl
  rwa [hfun] at hli

/-- Combined concrete sanity witness over `ZMod 2`: $x_0$ and $x_0 x_1$ are linearly independent
modulo `NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ`, whereas $x_0^2 - x_0$ lies in
`NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ`. -/
theorem zmod2_fieldIdentity_sanity :
    LinearIndependent (ZMod 2)
        ((NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ).mkQ ∘
          ![NonUnitalFreeAlgebra.of (R := ZMod 2) 0,
            NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 1]) ∧
      NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 0 -
          NonUnitalFreeAlgebra.of 0 ∈
        NonUnitalAlgebra.ordinaryTIdeal (ZMod 2) (ZMod 2) ℕ :=
  ⟨linearIndependent_of_zero_and_of_zero_mul_of_one_mod_ordinaryTIdeal_zmod2,
    of_zero_sq_sub_of_zero_mem_ordinaryTIdeal_zmod2⟩

end Papers.arxiv_2105_03359
