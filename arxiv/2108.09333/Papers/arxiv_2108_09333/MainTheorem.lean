module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09333.DynatomicPolynomials
public import Papers.arxiv_2108_09333.NecklaceOperators

import Papers.arxiv_2108_09333.AlgClosedPolyHelpers

/-!
# Composition Algebras, Main Theorem on Universal Relations, and Dynamical Necklace Polynomials

This module formalizes Sections 2.5, 3, and 3.1 of Doyle–Fili–Hyde:
- **Composition algebras & polynomial composition action** (`CompositionAlgebra C R` in
  `CompositionRing.lean`), the polynomial composition action (`polyComp`,
  `no_compositionAlgebra_freeCompositionRing_ratPoly`), Example 2.18 (`example_poly_comp_action`),
  $f$-stability of polynomials (`IsPolyStable`, `isPolyStable_iff_roots_invariant`), Lemma 2.20
  (`polyIterate_sub_isPolyStable`), and Lemma 2.21 (`polyComp_congr_of_quotCompEq`).
- **Main Theorem (Theorem 1.1 / Theorem 3.1)**: universal divisibility relations
  $\Phi_{f,m,n}(x) \mid \Phi_{f,c,d}(x) - 1$ (`genDynatomicPoly_dvd_genDynatomicPoly_sub_one` and
  `genDynatomicPoly_dvd_genDynatomicPoly_sub_one_alt`), proved by descending from the generic
  polynomial via separability and root evaluation.
- **Example 3.3 & Section 3.1**: sharpness of condition (1) for $d = 6$ and $f_a(x) = x^2 + a$
  (`example_poly_six_quadratic`), the additive $\Psi$-action (`addPsiAction`), dynamical necklace
  polynomials $M_{f,d}(x)$ (`dynNecklacePoly`, `dynNecklacePolyCleared`), and Proposition 3.6
  (`iterate_sub_dvd_dynNecklacePoly`, `iterate_sub_dvd_dynNecklacePolyCleared`).

## Main declarations
- `Papers.arxiv_2108_09333.polyCompEnd`, `Papers.arxiv_2108_09333.polyComp`,
  `Papers.arxiv_2108_09333.no_compositionAlgebra_freeCompositionRing_ratPoly`.
- `Papers.arxiv_2108_09333.IsPolyStable`,
  `Papers.arxiv_2108_09333.isPolyStable_iff_roots_invariant`,
  `Papers.arxiv_2108_09333.polyIterate_sub_isPolyStable`,
  `Papers.arxiv_2108_09333.polyComp_congr_of_quotCompEq`.
- `Papers.arxiv_2108_09333.genDynatomicPoly_dvd_genDynatomicPoly_sub_one`,
  `Papers.arxiv_2108_09333.genDynatomicPoly_dvd_genDynatomicPoly_sub_one_alt`.
- `Papers.arxiv_2108_09333.example_poly_six_quadratic`,
  `Papers.arxiv_2108_09333.addPsiAction`, `Papers.arxiv_2108_09333.dynNecklacePoly`,
  `Papers.arxiv_2108_09333.dynNecklacePolyCleared`,
  `Papers.arxiv_2108_09333.iterate_sub_dvd_dynNecklacePoly`,
  `Papers.arxiv_2108_09333.iterate_sub_dvd_dynNecklacePolyCleared`.

## Source correspondence
- Section 2.5 (``, ``): `polyCompEnd`,
  `polyComp`, `no_compositionAlgebra_freeCompositionRing_ratPoly`, `example_poly_comp_action`,
  `IsPolyStable`, `isPolyStable_iff_roots_invariant`, `polyIterate_sub_isPolyStable`,
  `polyComp_congr_of_quotCompEq`.
- Section 1 & Section 3 (``, ``):
  `genDynatomicPoly_dvd_genDynatomicPoly_sub_one`,
  `genDynatomicPoly_dvd_genDynatomicPoly_sub_one_alt`, `example_poly_six_quadratic`.
- Section 3.1: `addPsiAction`, `dynNecklacePoly`, `dynNecklacePolyCleared`,
  `iterate_sub_dvd_dynNecklacePoly`, `iterate_sub_dvd_dynNecklacePolyCleared`.

## Formalization notes
- Section 2.5 (lines 585–591): the unrestricted $\mathbb{Z}\{S\}$-composition algebra extension
  on $R$ violates $r \circ (g \circ h) = (r \circ g) \circ h$ whenever $2r^2 \ne 0$ (counterexample
  `no_compositionAlgebra_freeCompositionRing_ratPoly`), whereas mixed associativity holds on
  generators $[s]$ (`FreeCompositionRing.evalAction_comp_gen`, `polyComp_comp_gen`).
-/

@[expose] public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial Papers.arxiv_2108_09333

/-! ### Section 2.5: Composition algebras and `f`-stable polynomials -/

/-- The right action of `Multiplicative ℕ` on `R[X]` sending `f^k` to pre-composition
`g ↦ g.comp (f.polyIterate k)`. -/
noncomputable def polyCompEnd {R : Type*} [CommRing R] (f : R[X]) (s : Multiplicative ℕ) :
    R[X] →+* R[X] where
  toFun g := g.comp (f.polyIterate (Multiplicative.toAdd s))
  map_one' := Polynomial.one_comp
  map_mul' _ _ := Polynomial.mul_comp _ _ _
  map_zero' := Polynomial.zero_comp
  map_add' _ _ := Polynomial.add_comp

/-- Evaluation `g ∘ α` of `α ∈ ℤ{f}` on a polynomial `g ∈ R[X]`, extending
`g ∘ [f^k] = g(f^k(x))` as a unital ring homomorphism in `α`. -/
noncomputable def polyComp {R : Type*} [CommRing R] (f g : R[X])
    (α : FreeCompositionRing (Multiplicative ℕ)) : R[X] :=
  FreeCompositionRing.evalAction (fun s ↦ polyCompEnd f s g) α

@[simp] lemma polyComp_gen {R : Type*} [CommRing R] (f g : R[X]) (s : Multiplicative ℕ) :
    polyComp f g (FreeCompositionRing.gen s) = g.comp (f.polyIterate (Multiplicative.toAdd s)) :=
  FreeCompositionRing.evalAction_gen _ s

@[simp] lemma polyComp_add {R : Type*} [CommRing R] (f g : R[X])
    (α β : FreeCompositionRing (Multiplicative ℕ)) :
    polyComp f g (α + β) = polyComp f g α + polyComp f g β :=
  map_add (FreeCompositionRing.evalAction _) α β

@[simp] lemma polyComp_sub {R : Type*} [CommRing R] (f g : R[X])
    (α β : FreeCompositionRing (Multiplicative ℕ)) :
    polyComp f g (α - β) = polyComp f g α - polyComp f g β :=
  map_sub (FreeCompositionRing.evalAction _) α β

@[simp] lemma polyComp_mul {R : Type*} [CommRing R] (f g : R[X])
    (α β : FreeCompositionRing (Multiplicative ℕ)) :
    polyComp f g (α * β) = polyComp f g α * polyComp f g β :=
  map_mul (FreeCompositionRing.evalAction _) α β

@[simp] lemma polyComp_zero {R : Type*} [CommRing R] (f g : R[X]) : polyComp f g 0 = 0 :=
  map_zero (FreeCompositionRing.evalAction _)

@[simp] lemma polyComp_one {R : Type*} [CommRing R] (f g : R[X]) : polyComp f g 1 = 1 :=
  map_one (FreeCompositionRing.evalAction _)

@[simp] lemma polyComp_compOne {R : Type*} [CommRing R] (f g : R[X]) :
    polyComp f g CompositionRing.compOne = g := by
  change FreeCompositionRing.evalAction (fun s ↦ polyCompEnd f s g)
    (FreeCompositionRing.gen (1 : Multiplicative ℕ)) = g
  rw [FreeCompositionRing.evalAction_gen]
  change g.comp (f.polyIterate (Multiplicative.toAdd (1 : Multiplicative ℕ))) = g
  simp

lemma polyComp_comp_gen {R : Type*} [CommRing R] (f g : R[X]) (s : Multiplicative ℕ)
    (α : FreeCompositionRing (Multiplicative ℕ)) :
    polyComp f g (FreeCompositionRing.genComp s α) =
      polyComp f (g.comp (f.polyIterate (Multiplicative.toAdd s))) α :=
  FreeCompositionRing.evalAction_comp_gen (polyCompEnd f)
    (fun s t h ↦ by
      change (h.comp (f.polyIterate (Multiplicative.toAdd s))).comp
          (f.polyIterate (Multiplicative.toAdd t)) =
        h.comp (f.polyIterate (Multiplicative.toAdd (s * t)))
      rw [Polynomial.comp_assoc, ← Polynomial.polyIterate_add, toAdd_mul])
    g s α

/-- Counterexample to Section 2.5 (lines 585–591): for any polynomial `f ∈ ℚ[X]`, the polynomial
composition action on `ℚ[X]` cannot satisfy Definition 2.17(1) (`r ∘ (α ∘ β) = (r ∘ α) ∘ β`)
for all `α, β ∈ ℤ{f}`, since `X ∘ (([1] + [1]) ∘ [1]^2) = 2 X^2` whereas
`(X ∘ ([1] + [1])) ∘ [1]^2 = 4 X^2`. -/
theorem no_compositionAlgebra_freeCompositionRing_ratPoly (f : ℚ[X]) :
    ¬ ∃ inst : CompositionAlgebra (FreeCompositionRing (Multiplicative ℕ)) ℚ[X],
      ∀ (g : ℚ[X]) (s : Multiplicative ℕ),
        inst.compAct g (FreeCompositionRing.gen s) =
          g.comp (f.polyIterate (Multiplicative.toAdd s)) := by
  rintro ⟨inst, hgen⟩
  let u : FreeCompositionRing (Multiplicative ℕ) :=
    FreeCompositionRing.gen 1 + FreeCompositionRing.gen 1
  let v : FreeCompositionRing (Multiplicative ℕ) :=
    FreeCompositionRing.gen 1 * FreeCompositionRing.gen 1
  have hu : inst.compAct Polynomial.X u = (2 : ℚ[X]) * Polynomial.X := by
    rw [inst.compAct_add, hgen]
    simp [two_mul]
  have hcomp : CompositionRing.comp u v = v + v := by
    change FreeCompositionRing.comp u v = v + v
    rw [FreeCompositionRing.comp_add, FreeCompositionRing.gen_comp, FreeCompositionRing.genComp_mul,
      FreeCompositionRing.genComp_gen, mul_one]
  have hlhs : inst.compAct Polynomial.X (CompositionRing.comp u v) =
      (2 : ℚ[X]) * Polynomial.X ^ 2 := by
    rw [hcomp, inst.compAct_add, inst.compAct_mul, hgen]
    simp [sq, two_mul]
  have hrhs : inst.compAct (inst.compAct Polynomial.X u) v =
      (4 : ℚ[X]) * Polynomial.X ^ 2 := by
    rw [hu, inst.compAct_mul, hgen]
    simp
    ring
  have heq : (2 : ℚ[X]) * Polynomial.X ^ 2 = (4 : ℚ[X]) * Polynomial.X ^ 2 := by
    rw [← hlhs, ← hrhs, inst.compAct_comp]
  have hcoeff := congr_arg (fun p : ℚ[X] ↦ p.coeff 2) heq
  norm_num at hcoeff

/-- Example 2.18: explicit action of `([f^5] - [1])([f^3] - [1])` on a polynomial `g`. -/
theorem example_poly_comp_action {R : Type*} [CommRing R] (f g : R[X]) :
    polyComp f g ((FreeCompositionRing.gen (Multiplicative.ofAdd 5) -
        FreeCompositionRing.gen (Multiplicative.ofAdd 0)) *
      (FreeCompositionRing.gen (Multiplicative.ofAdd 3) -
        FreeCompositionRing.gen (Multiplicative.ofAdd 0))) =
      (g.comp (f.polyIterate 5) - g) * (g.comp (f.polyIterate 3) - g) := by
  simp

/-- Definition 2.19: a polynomial `q(x)` is `f`-stable if `q(x)` divides `q(f(x))`. -/
def IsPolyStable {R : Type*} [CommRing R] (f q : R[X]) : Prop :=
  q ∣ q.comp f

@[simp]
lemma isPolyStable_iff {R : Type*} [CommRing R] (f q : R[X]) :
    IsPolyStable f q ↔ q ∣ q.comp f :=
  Iff.rfl

/-- For a separable polynomial `q(x) ∈ K[x]`, `q` is `f`-stable if and only if `f` maps the roots
of `q` in `AlgebraicClosure K` into themselves. -/
theorem isPolyStable_iff_roots_invariant {K : Type*} [Field K] {f q : K[X]}
    (hq : q.Separable) :
    IsPolyStable f q ↔
      ∀ α : AlgebraicClosure K,
        Polynomial.aeval α q = 0 → Polynomial.aeval (Polynomial.aeval α f) q = 0 := by
  rw [isPolyStable_iff]
  constructor
  · rintro ⟨u, hu⟩ α hα
    have hcomp : Polynomial.aeval α (q.comp f) = 0 := by
      rw [hu, map_mul, hα, zero_mul]
    rwa [Polynomial.aeval_comp] at hcomp
  · intro hroots
    refine dvd_of_separable_of_aeval_eq_zero hq fun α hα ↦ ?_
    rw [Polynomial.aeval_comp]
    exact hroots α hα

/-- Lemma 2.20 (``): `f^{m+n}(x) - f^m(x)` is `f`-stable for all `m, n : ℕ`. -/
theorem polyIterate_sub_isPolyStable {R : Type*} [CommRing R] (f : R[X]) (m n : ℕ) :
    IsPolyStable f (f.polyIterate (m + n) - f.polyIterate m) := by
  rw [isPolyStable_iff, Polynomial.sub_comp, ← Polynomial.polyIterate_succ_right,
    Polynomial.polyIterate_succ, ← Polynomial.polyIterate_succ_right, Polynomial.polyIterate_succ]
  exact sub_dvd_comp_sub_comp f (f.polyIterate (m + n)) (f.polyIterate m)

private lemma poly_comp_dvd_comp {R : Type*} [CommRing R] {p q : R[X]} (h : p ∣ q) (r : R[X]) :
    p.comp r ∣ q.comp r := by
  obtain ⟨u, rfl⟩ := h; exact ⟨u.comp r, Polynomial.mul_comp p u r⟩

lemma polyIterate_sub_dvd_comp_iterate {R : Type*} [CommRing R] (f : R[X]) (m n k : ℕ) :
    f.polyIterate (m + n) - f.polyIterate m ∣
      (f.polyIterate (m + n) - f.polyIterate m).comp (f.polyIterate k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Polynomial.polyIterate_succ_right, ← Polynomial.comp_assoc]
    exact dvd_trans (polyIterate_sub_isPolyStable f m n) (poly_comp_dvd_comp ih f)

lemma polyIterate_sub_dvd_of_cyclicTailRel {R : Type*} [CommRing R] (f : R[X])
    {m n a b : ℕ} (h : cyclicTailRel m n a b) :
    f.polyIterate (m + n) - f.polyIterate m ∣ f.polyIterate a - f.polyIterate b := by
  rcases h with rfl | ⟨ha, hb, hmod⟩
  · simp
  · have hstep : ∀ r q : ℕ,
        f.polyIterate (m + n) - f.polyIterate m ∣
          f.polyIterate (m + r + n * q) - f.polyIterate (m + r) := by
      intro r q
      induction q with
      | zero => simp
      | succ q ih =>
        have hsplit : f.polyIterate (m + r + n * (q + 1)) - f.polyIterate (m + r) =
            (f.polyIterate (m + n) - f.polyIterate m).comp (f.polyIterate (r + n * q)) +
              (f.polyIterate (m + r + n * q) - f.polyIterate (m + r)) := by
          rw [Polynomial.sub_comp, ← Polynomial.polyIterate_add, ← Polynomial.polyIterate_add]
          have h1 : m + n + (r + n * q) = m + r + n * (q + 1) := by ring
          have h2 : m + (r + n * q) = m + r + n * q := by ring
          rw [h1, h2]; ring
        rw [hsplit]
        exact dvd_add (polyIterate_sub_dvd_comp_iterate f m n (r + n * q)) ih
    have hordered : ∀ u v : ℕ, m ≤ u → u ≤ v → u ≡ v [MOD n] →
        f.polyIterate (m + n) - f.polyIterate m ∣ f.polyIterate v - f.polyIterate u := by
      intro u v hu huv hmv
      obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hmv
      have hdiff : v - u = n * k.toNat := by
        rcases eq_or_ne n 0 with rfl | hn0
        · have huv' : u = v := Nat.modEq_zero_iff.mp hmv; omega
        · have hn1 : (1 : ℤ) ≤ n := by omega
          have hk0 : 0 ≤ k := by nlinarith
          zify [huv] at hk ⊢
          nlinarith [Int.toNat_of_nonneg hk0]
      have hv_eq : v = m + (u - m) + n * k.toNat := by omega
      have hu_eq : u = m + (u - m) := by omega
      rw [hv_eq]
      nth_rw 2 [hu_eq]
      exact hstep (u - m) k.toNat
    rcases le_total a b with hab | hba
    · rw [← dvd_neg, neg_sub]
      exact hordered a b ha hab hmod
    · exact hordered b a hb hba hmod.symm

/-- Lemma 2.21 (``): if `α ≡ β mod ℤ_{m,n}{f}`, then
`f^{m+n}(x) - f^m(x)` divides `g(x) ∘ α - g(x) ∘ β` for every `g(x) ∈ R[x]`. -/
theorem polyComp_congr_of_quotCompEq {R : Type*} [CommRing R] (f g : R[X]) {m n : ℕ}
    {α β : FreeCompositionRing (Multiplicative ℕ)} (h : QuotCompEq m n α β) :
    f.polyIterate (m + n) - f.polyIterate m ∣ polyComp f g α - polyComp f g β := by
  let I : Ideal R[X] := Ideal.span {f.polyIterate (m + n) - f.polyIterate m}
  let π : R[X] →+* (R[X] ⧸ I) := Ideal.Quotient.mk I
  let barAct : QuotCyclicMonoid m n → (R[X] ⧸ I) := fun q ↦
    Quotient.liftOn' q
      (fun s ↦ π (g.comp (f.polyIterate (Multiplicative.toAdd s))))
      fun s t hst ↦ by
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        exact dvd_trans (polyIterate_sub_dvd_of_cyclicTailRel f hst)
          (sub_dvd_comp_sub_comp g _ _)
  have hfactor : ∀ γ : FreeCompositionRing (Multiplicative ℕ),
      π (polyComp f g γ) =
        FreeCompositionRing.evalAction barAct (toQuotCyclicCompRing m n γ) := by
    intro γ
    change π (FreeCompositionRing.evalAction (fun s ↦ polyCompEnd f s g) γ) =
      FreeCompositionRing.evalAction barAct (FreeCompositionRing.map (toQuotCyclicMonoid m n) γ)
    rw [FreeCompositionRing.ringHom_comp_evalAction, FreeCompositionRing.map_def,
      FreeCompositionRing.evalAction_rename]
    rfl
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  rw [hfactor α, hfactor β, (quotCompEq_def _ _ _ _).mp h]

/-! ### Section 3: Main Theorem on universal dynamical unit relations -/

section MainTheoremProof

private lemma compRingPowEnd_gen_sub_one (k : ℕ) :
    compRingPowEnd k (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
      FreeCompositionRing.gen (Multiplicative.ofAdd 0)) =
      FreeCompositionRing.gen (Multiplicative.ofAdd k) -
        FreeCompositionRing.gen (Multiplicative.ofAdd 0) := by
  change FreeCompositionRing.map (cyclicPowEnd k)
      (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
        FreeCompositionRing.gen (Multiplicative.ofAdd 0)) = _
  rw [FreeCompositionRing.map_def, map_sub,
    FreeCompositionRing.rename_gen, FreeCompositionRing.rename_gen]
  change FreeCompositionRing.gen (Multiplicative.ofAdd (k * 1)) -
    FreeCompositionRing.gen (Multiplicative.ofAdd (k * 0)) = _
  simp

private lemma polyComp_X_powPsi {R : Type*} [CommRing R] (f : R[X])
    (α : FreeCompositionRing (Multiplicative ℕ)) (ψ : NecklaceRing ℕ) :
    polyComp f Polynomial.X (powPsi α ψ) =
      ψ.coeff.prod fun k c ↦ (polyComp f Polynomial.X (compRingPowEnd k α)) ^ c := by
  let ev : FreeCompositionRing (Multiplicative ℕ) →+* R[X] :=
    FreeCompositionRing.evalAction
      (fun s ↦ Polynomial.X.comp (f.polyIterate (Multiplicative.toAdd s)))
  change ev (ψ.coeff.prod fun k c ↦ (compRingPowEnd k α) ^ c) = _
  rw [map_finsuppProd]
  refine Finsupp.prod_congr fun k _ ↦ ?_
  rw [map_pow]; rfl

private lemma polyComp_X_powPsi_moebius {R : Type*} [CommRing R] (f : R[X]) (d : ℕ)
    (w : ℤ → ℕ) (p : ℤ → Prop) [DecidablePred p]
    (hw : ∀ x : ℤ, x.natAbs ≤ 1 → w x = if p x then 1 else 0) :
    polyComp f Polynomial.X
      (powPsi (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
        FreeCompositionRing.gen (Multiplicative.ofAdd 0))
        (∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (w (ArithmeticFunction.moebius e)))) =
      ∏ e ∈ d.divisors with p (ArithmeticFunction.moebius e),
        (f.polyIterate (d / e) - Polynomial.X) := by
  classical
  rw [polyComp_X_powPsi]
  have hterm : ∀ k : ℕ,
      polyComp f Polynomial.X
        (compRingPowEnd k (FreeCompositionRing.gen (Multiplicative.ofAdd 1) -
          FreeCompositionRing.gen (Multiplicative.ofAdd 0))) =
        f.polyIterate k - Polynomial.X := by
    intro k
    rw [compRingPowEnd_gen_sub_one, polyComp_sub, polyComp_gen, polyComp_gen]; simp
  simp_rw [hterm]
  rw [Finset.prod_filter]
  let ψ := ∑ x ∈ d.divisors, MonoidAlgebra.single (d / x) (w (ArithmeticFunction.moebius x))
  have hsum_coeff : ∀ k : ℕ, ψ.coeff k =
      ∑ i ∈ d.divisors,
        (MonoidAlgebra.single (d / i) (w (ArithmeticFunction.moebius i))).coeff k := by
    intro k
    dsimp only [ψ]
    induction d.divisors using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hcoeff : ∀ e ∈ d.divisors, ψ.coeff (d / e) = w (ArithmeticFunction.moebius e) := by
    intro e he
    rw [hsum_coeff, Finset.sum_eq_single e]
    · simp
    · intro x hx hxe
      have hdiv_ne : d / x ≠ d / e := by
        intro hdiv
        have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx)
        have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he)
        have hd_pos : 0 < d := Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2
        rw [hdiv] at h1
        exact hxe (Nat.eq_of_mul_eq_mul_left
          (Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_divisors (m := d) he))
            (Nat.pos_of_mem_divisors he)) (h1.trans h2.symm))
      rw [MonoidAlgebra.single, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv_ne)]
    · intro hnot
      exact False.elim (hnot he)
  have hsupp_sub : ψ.coeff.support ⊆ Finset.image (fun e ↦ d / e) d.divisors := by
    intro y hy
    rw [Finsupp.mem_support_iff, hsum_coeff] at hy
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    refine Finset.mem_image.mpr ⟨e, he, ?_⟩
    by_contra hne'
    rw [MonoidAlgebra.single, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne')] at hne
    exact hne rfl
  change ψ.coeff.prod (fun k c ↦ (f.polyIterate k - Polynomial.X) ^ c) = _
  rw [Finsupp.prod_of_support_subset _ hsupp_sub _ (fun _ _ ↦ pow_zero _)]
  have hinj : Set.InjOn (fun e ↦ d / e) ↑d.divisors := by
    intro e₁ he₁ e₂ he₂ hdiv
    dsimp only at hdiv
    have he₁' := Finset.mem_coe.mp he₁
    have he₂' := Finset.mem_coe.mp he₂
    have hdvd₁ : e₁ ∣ d := Nat.dvd_of_mem_divisors he₁'
    have hdvd₂ : e₂ ∣ d := Nat.dvd_of_mem_divisors he₂'
    have hpos₂ : 0 < e₂ := Nat.pos_of_mem_divisors he₂'
    have h1 := Nat.div_mul_cancel hdvd₁
    have h2 := Nat.div_mul_cancel hdvd₂
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (Nat.mem_divisors.mp he₂').2
    rw [hdiv] at h1
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.div_pos (Nat.le_of_dvd hd_pos hdvd₂) hpos₂) (h1.trans h2.symm)
  rw [Finset.prod_image hinj]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have habs : (ArithmeticFunction.moebius e).natAbs ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := e)
    rw [abs_le] at h
    rcases Int.natAbs_eq (ArithmeticFunction.moebius e) with h' | h' <;> omega
  rw [hcoeff e he, hw _ habs]
  split_ifs <;> simp

private lemma polyComp_X_dynatomicCompPos {R : Type*} [CommRing R] (f : R[X]) (d : ℕ) :
    polyComp f Polynomial.X (dynatomicCompPos d) = dynatomicPosProd f d :=
  polyComp_X_powPsi_moebius f d Int.toNat (· = 1) fun x habs ↦ by
    split_ifs <;> rcases Int.natAbs_eq x with h | h <;> omega

private lemma polyComp_X_dynatomicCompNeg {R : Type*} [CommRing R] (f : R[X]) (d : ℕ) :
    polyComp f Polynomial.X (dynatomicCompNeg d) = dynatomicNegProd f d :=
  polyComp_X_powPsi_moebius f d (fun x ↦ (-x).toNat) (· = -1) fun x habs ↦ by
    split_ifs <;> rcases Int.natAbs_eq x with h | h <;> omega

private lemma genericFieldPoly_deg_lc {k : ℕ} (hk : 2 ≤ k) :
    let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
    let Lℚ := FractionRing Rℚ
    let fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
    2 ≤ fL.natDegree ∧ IsUnit fL.leadingCoeff := by
  dsimp only
  set Rℚ := MvPolynomial (Fin (k + 1)) ℚ
  set Lℚ := FractionRing Rℚ
  set fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
  have hdeg : fL.natDegree = k := by
    dsimp only [fL]
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _),
      natDegree_genericPoly]
  exact ⟨by omega, Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega))⟩

private lemma genericField_case_zero {k : ℕ} (hk : 2 ≤ k) {m d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (h1 : 0 < m ∨ ¬ (n ∣ d))
    (h2 : m ≤ cocore d) (h3 : (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
    let Lℚ := FractionRing Rℚ
    let fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
    genDynatomicPoly fL m n ∣ dynatomicPoly fL d - 1 := by
  dsimp only
  set Rℚ := MvPolynomial (Fin (k + 1)) ℚ
  set Lℚ := FractionRing Rℚ
  set fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
  obtain ⟨hfL_deg', hfL_lc⟩ := genericFieldPoly_deg_lc hk
  have hsep_mn : (genDynatomicPoly fL m n).Separable :=
    genericPoly_genDynatomicPoly_separable (K := ℚ) hk m hn
  refine dvd_of_separable_of_aeval_eq_zero hsep_mn fun α hα ↦ ?_
  rw [map_sub, map_one, sub_eq_zero]
  have hcongr := dynatomicCompPos_congr_neg (d := d) hn hd h2 h3
  have hdvd_diff : fL.polyIterate (m + n) - fL.polyIterate m ∣
      dynatomicPosProd fL d - dynatomicNegProd fL d := by
    rw [← polyComp_X_dynatomicCompPos fL d, ← polyComp_X_dynatomicCompNeg fL d]
    exact polyComp_congr_of_quotCompEq fL Polynomial.X hcongr
  have hdvd_iter : genDynatomicPoly fL m n ∣ fL.polyIterate (m + n) - fL.polyIterate m := by
    rw [iterate_sub_eq_prod_genDynatomicPoly hfL_deg' hfL_lc m hn]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.self_mem_range_succ m))
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
  have hα_diff : Polynomial.aeval α (dynatomicPosProd fL d - dynatomicNegProd fL d) = 0 := by
    obtain ⟨Q, hQ⟩ := dvd_trans hdvd_iter hdvd_diff
    rw [hQ, map_mul, hα, zero_mul]
  rw [map_sub, sub_eq_zero] at hα_diff
  have hneg_ne : Polynomial.aeval α (dynatomicNegProd fL d) ≠ 0 := by
    change Polynomial.aeval α
      (∏ e ∈ d.divisors with ArithmeticFunction.moebius e = -1,
        (fL.polyIterate (d / e) - Polynomial.X)) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
    set q := d / e
    have hqd : q ∣ d := Nat.div_dvd_of_dvd he.1.1
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) he.1.1) he_pos
    let N := q * n
    have hN_pos : 1 ≤ N := Nat.mul_pos hq_pos hn
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hnot_dvd : ¬ (n ∣ d) := h1.resolve_left (by omega)
      have hnot_nq : ¬ (n ∣ q) := fun hnq ↦ hnot_dvd (dvd_trans hnq hqd)
      have hsep_N : (fL.polyIterate N - Polynomial.X).Separable := by
        have h0 := genericPoly_iterate_sub_separable (K := ℚ) hk 0 hN_pos
        dsimp only at h0
        rwa [zero_add, Polynomial.polyIterate_zero] at h0
      have hmul_dvd :
          dynatomicPoly fL n * (fL.polyIterate q - Polynomial.X) ∣
            fL.polyIterate N - Polynomial.X := by
        rw [← prod_dynatomicPoly hfL_deg' hfL_lc hN_pos,
          ← prod_dynatomicPoly hfL_deg' hfL_lc hq_pos]
        have hn_mem : n ∈ N.divisors :=
          Nat.mem_divisors.mpr ⟨dvd_mul_left n q, Nat.ne_of_gt hN_pos⟩
        have hsub : q.divisors ⊆ N.divisors.erase n := by
          intro j hj
          rw [Nat.mem_divisors] at hj
          rw [Finset.mem_erase, Nat.mem_divisors]
          refine ⟨?_, dvd_trans hj.1 (dvd_mul_right q n), Nat.ne_of_gt hN_pos⟩
          rintro rfl; exact hnot_nq hj.1
        rw [← Finset.mul_prod_erase _ _ hn_mem]
        exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
      have hα0 : Polynomial.aeval α (dynatomicPoly fL n) = 0 := by
        rwa [genDynatomicPoly_zero] at hα
      exact aeval_ne_zero_of_separable_mul_dvd hsep_N hmul_dvd hα0
    · have hsep_mN : (fL.polyIterate (m + N) - fL.polyIterate m).Separable :=
        genericPoly_iterate_sub_separable (K := ℚ) hk m hN_pos
      have hmul_dvd :
          genDynatomicPoly fL m n * (fL.polyIterate q - Polynomial.X) ∣
            fL.polyIterate (m + N) - fL.polyIterate m := by
        rw [iterate_sub_eq_prod_genDynatomicPoly hfL_deg' hfL_lc m hN_pos]
        have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hm_mem_erase : m ∈ (Finset.range (m + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.self_mem_range_succ m⟩
        rw [← Finset.mul_prod_erase _ _ h0_mem, mul_comm (genDynatomicPoly fL m n)]
        refine mul_dvd_mul ?_ ?_
        · have h0_eq : ∏ j ∈ N.divisors, genDynatomicPoly fL 0 j =
              fL.polyIterate N - Polynomial.X := by
            simp_rw [genDynatomicPoly_zero]; exact prod_dynatomicPoly hfL_deg' hfL_lc hN_pos
          rw [h0_eq]; exact polyIterate_sub_dvd_of_dvd fL (dvd_mul_right q n)
        · refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hm_mem_erase)
          exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_mul_left n q, by omega⟩)
      exact aeval_ne_zero_of_separable_mul_dvd hsep_mN hmul_dvd hα
  have hmul := congr_arg (Polynomial.aeval α)
    (dynatomicNegProd_mul_dynatomicPoly hfL_deg' hfL_lc hd)
  rw [map_mul, hα_diff] at hmul
  exact mul_left_cancel₀ hneg_ne (hmul.trans (mul_one _).symm)

private lemma genericField_genDynatomicPoly_dvd_sub_one {k : ℕ} (hk : 2 ≤ k)
    {c m d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (h1 : c < m ∨ ¬ (n ∣ d))
    (h2 : m - (c - 1) ≤ cocore d) (h3 : (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
    let Lℚ := FractionRing Rℚ
    let fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
    genDynatomicPoly fL m n ∣ genDynatomicPoly fL c d - 1 := by
  dsimp only
  set Rℚ := MvPolynomial (Fin (k + 1)) ℚ
  set Lℚ := FractionRing Rℚ
  set fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [genDynatomicPoly_zero]
    exact genericField_case_zero hk hd hn h1 (by simpa using h2) h3
  · obtain ⟨hfL_deg', hfL_lc⟩ := genericFieldPoly_deg_lc hk
    have hsep_mn : (genDynatomicPoly fL m n).Separable :=
      genericPoly_genDynatomicPoly_separable (K := ℚ) hk m hn
    refine dvd_of_separable_of_aeval_eq_zero hsep_mn fun α hα ↦ ?_
    rw [map_sub, map_one, sub_eq_zero]
    have hdvd_m : genDynatomicPoly fL m n ∣ (dynatomicPoly fL n).comp (fL.polyIterate m) := by
      rw [← prod_genDynatomicPoly_range hfL_deg' hfL_lc m hn]
      exact Finset.dvd_prod_of_mem _ (Finset.self_mem_range_succ m)
    have hroot_shift : ∀ r : ℕ,
        Polynomial.aeval (Polynomial.aeval α (fL.polyIterate r))
          (genDynatomicPoly fL (m - r) n) = 0 := by
      intro r
      by_cases hrm : r ≤ m
      · have hdecomp : m = (m - r) + r := (Nat.sub_add_cancel hrm).symm
        have hβ_prod : Polynomial.aeval (Polynomial.aeval α (fL.polyIterate r))
            ((dynatomicPoly fL n).comp (fL.polyIterate (m - r))) = 0 := by
          rw [← Polynomial.aeval_comp, Polynomial.comp_assoc, ← Polynomial.polyIterate_add,
            ← hdecomp]
          obtain ⟨Q, hQ⟩ := hdvd_m
          rw [hQ, map_mul, hα, zero_mul]
        rcases Nat.eq_zero_or_pos (m - r) with hmr0 | hmr_pos
        · rw [hmr0, genDynatomicPoly_zero]; simpa [hmr0] using hβ_prod
        · have hmr_step : m - r = (m - r - 1) + 1 := (Nat.sub_add_cancel hmr_pos).symm
          rw [hmr_step, ← mul_genDynatomicPoly_succ hfL_deg' hfL_lc (m - r - 1) hn,
            map_mul, mul_eq_zero] at hβ_prod
          rcases hβ_prod with hprev | hcurr
          · exfalso
            have hm_step : m = (m - 1) + 1 := by omega
            have hsep_m : (fL.polyIterate (m + n) - fL.polyIterate m).Separable :=
              genericPoly_iterate_sub_separable (K := ℚ) hk m hn
            have hmul_dvd : genDynatomicPoly fL m n *
                ((dynatomicPoly fL n).comp (fL.polyIterate (m - 1))) ∣
                fL.polyIterate (m + n) - fL.polyIterate m := by
              rw [iterate_sub_eq_prod_genDynatomicPoly hfL_deg' hfL_lc m hn]
              have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
              rw [Finset.prod_comm, ← Finset.mul_prod_erase _ _ hn_mem]
              have hprod_m : ∏ i ∈ Finset.range (m + 1), genDynatomicPoly fL i n =
                  (dynatomicPoly fL n).comp (fL.polyIterate (m - 1)) * genDynatomicPoly fL m n := by
                conv_lhs => rw [hm_step, Finset.prod_range_succ,
                  prod_genDynatomicPoly_range hfL_deg' hfL_lc (m - 1) hn]
                rw [← hm_step]
              rw [hprod_m, mul_comm ((dynatomicPoly fL n).comp _), mul_assoc]
              exact mul_dvd_mul_left _ (dvd_mul_right _ _)
            have hα_prev : Polynomial.aeval α
                ((dynatomicPoly fL n).comp (fL.polyIterate (m - 1))) = 0 := by
              have hadd : (m - r - 1) + r = m - 1 := by omega
              rw [← hadd, Polynomial.polyIterate_add, ← Polynomial.comp_assoc,
                Polynomial.aeval_comp]
              exact hprev
            exact aeval_ne_zero_of_separable_mul_dvd hsep_m hmul_dvd hα hα_prev
          · rwa [← hmr_step] at hcurr
      · have hmr0 : m - r = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hmr0, genDynatomicPoly_zero]
        have hβm : Polynomial.aeval (Polynomial.aeval α (fL.polyIterate m))
            (dynatomicPoly fL n) = 0 := by
          rw [← Polynomial.aeval_comp]
          obtain ⟨Q, hQ⟩ := hdvd_m
          rw [hQ, map_mul, hα, zero_mul]
        have hdvd_iter : dynatomicPoly fL n ∣
            (dynatomicPoly fL n).comp (fL.polyIterate (r - m)) := by
          rw [← prod_genDynatomicPoly_range hfL_deg' hfL_lc (r - m) hn,
            ← genDynatomicPoly_zero fL n]
          exact Finset.dvd_prod_of_mem (fun i ↦ genDynatomicPoly fL i n)
            (Finset.mem_range.mpr (Nat.zero_lt_succ (r - m)))
        have hr_eq : r = (r - m) + m := (Nat.sub_add_cancel (by omega)).symm
        rw [hr_eq, Polynomial.polyIterate_add, Polynomial.aeval_comp, ← Polynomial.aeval_comp]
        obtain ⟨Q, hQ⟩ := hdvd_iter
        rw [hQ, map_mul, hβm, zero_mul]
    have hstep_dvd : ∀ r : ℕ, 1 ≤ r → c - 1 ≤ r → r ≤ c →
        genDynatomicPoly fL (m - r) n ∣ dynatomicPoly fL d - 1 := by
      intro r hr1 hr hrc
      refine genericField_case_zero hk hd hn ?_ (le_trans (Nat.sub_le_sub_left hr m) h2) h3
      rcases h1 with hcm | hnot
      · exact Or.inl (by omega)
      · exact Or.inr hnot
    have hval_c :
        Polynomial.aeval (Polynomial.aeval α (fL.polyIterate c)) (dynatomicPoly fL d) = 1 := by
      obtain ⟨Q, hQ⟩ := hstep_dvd c hc (Nat.sub_le c 1) le_rfl
      have h0 := congr_arg (Polynomial.aeval (Polynomial.aeval α (fL.polyIterate c))) hQ
      rw [map_mul, hroot_shift c, zero_mul, map_sub, map_one] at h0
      exact sub_eq_zero.mp h0
    have hval_c1 : Polynomial.aeval (Polynomial.aeval α (fL.polyIterate (c - 1)))
        (dynatomicPoly fL d) = 1 := by
      rcases Nat.eq_or_lt_of_le hc with rfl | hc2
      · simp only [Nat.sub_self, Polynomial.polyIterate_zero, Polynomial.aeval_X]
        have hdvd_0 : genDynatomicPoly fL m n ∣ dynatomicPoly fL d - 1 := by
          refine genericField_case_zero hk hd hn ?_ (by simpa using h2) h3
          rcases h1 with hcm | hnot
          · exact Or.inl (by omega)
          · exact Or.inr hnot
        obtain ⟨Q, hQ⟩ := hdvd_0
        have h0 := congr_arg (Polynomial.aeval α) hQ
        rw [map_mul, hα, zero_mul, map_sub, map_one] at h0
        exact sub_eq_zero.mp h0
      · obtain ⟨Q, hQ⟩ := hstep_dvd (c - 1) (by omega) le_rfl (Nat.sub_le c 1)
        have h0 := congr_arg (Polynomial.aeval (Polynomial.aeval α (fL.polyIterate (c - 1)))) hQ
        rw [map_mul, hroot_shift (c - 1), zero_mul, map_sub, map_one] at h0
        exact sub_eq_zero.mp h0
    have hmul := congr_arg (Polynomial.aeval α)
      (mul_genDynatomicPoly_succ hfL_deg' hfL_lc (c - 1) hd)
    have hc_eq : c - 1 + 1 = c := Nat.sub_add_cancel hc
    rw [hc_eq, map_mul, Polynomial.aeval_comp, Polynomial.aeval_comp,
      hval_c, hval_c1, one_mul] at hmul
    exact hmul

private lemma genericField_genDynatomicPoly_dvd_sub_one_alt {k : ℕ} (hk : 2 ≤ k)
    {c m d : ℕ} (hd : 1 < d) (hmc : m + 1 ≤ c) :
    let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
    let Lℚ := FractionRing Rℚ
    let fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
    genDynatomicPoly fL m 1 ∣ genDynatomicPoly fL c d - 1 := by
  dsimp only
  set Rℚ := MvPolynomial (Fin (k + 1)) ℚ
  set Lℚ := FractionRing Rℚ
  set fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
  obtain ⟨hfL_deg', hfL_lc⟩ := genericFieldPoly_deg_lc hk
  have hsep_m1 : (genDynatomicPoly fL m 1).Separable :=
    genericPoly_genDynatomicPoly_separable (K := ℚ) hk m le_rfl
  refine dvd_of_separable_of_aeval_eq_zero hsep_m1 fun α hα ↦ ?_
  rw [map_sub, map_one, sub_eq_zero]
  have hdvd_m1 : genDynatomicPoly fL m 1 ∣ fL.polyIterate (m + 1) - fL.polyIterate m := by
    rw [iterate_sub_eq_prod_genDynatomicPoly hfL_deg' hfL_lc m le_rfl]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.self_mem_range_succ m))
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl 1, by omega⟩)
  have hfix_m : Polynomial.aeval α (fL.polyIterate (m + 1)) =
      Polynomial.aeval α (fL.polyIterate m) := by
    obtain ⟨Q, hQ⟩ := hdvd_m1
    have h0 := congr_arg (Polynomial.aeval α) hQ
    rw [map_mul, hα, zero_mul, map_sub] at h0
    exact sub_eq_zero.mp h0
  have hconst_tail : ∀ t : ℕ,
      Polynomial.aeval α (fL.polyIterate (m + t)) = Polynomial.aeval α (fL.polyIterate m) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : m + (t + 1) = (m + 1) + t := by omega
      have hstep : Polynomial.aeval α (fL.polyIterate ((m + 1) + t)) =
          Polynomial.aeval (Polynomial.aeval α (fL.polyIterate (m + 1))) (fL.polyIterate t) := by
        rw [Nat.add_comm (m + 1) t, Polynomial.polyIterate_add, Polynomial.aeval_comp]
      rw [h1, hstep, hfix_m, ← Polynomial.aeval_comp, ← Polynomial.polyIterate_add,
        Nat.add_comm t m, ih]
  set β := Polynomial.aeval α (fL.polyIterate m)
  have hβ_c : Polynomial.aeval α (fL.polyIterate c) = β := by
    have hc_eq : c = m + (c - m) := (Nat.add_sub_of_le (by omega)).symm
    rw [hc_eq]
    exact hconst_tail (c - m)
  have hβ_c1 : Polynomial.aeval α (fL.polyIterate (c - 1)) = β := by
    have hc1_eq : c - 1 = m + (c - 1 - m) := (Nat.add_sub_of_le (by omega)).symm
    rw [hc1_eq]
    exact hconst_tail (c - 1 - m)
  have hβ_fix : Polynomial.aeval β (fL.polyIterate 1 - Polynomial.X) = 0 := by
    dsimp only [β]
    rw [map_sub, Polynomial.aeval_X, ← Polynomial.aeval_comp, ← Polynomial.polyIterate_add,
      Nat.add_comm 1 m, hfix_m, sub_self]
  have hsep_d : (fL.polyIterate d - Polynomial.X).Separable := by
    have h0 := genericPoly_iterate_sub_separable (K := ℚ) hk 0 (by omega : 1 ≤ d)
    dsimp only at h0
    rwa [zero_add, Polynomial.polyIterate_zero] at h0
  have hmul_dvd :
      (fL.polyIterate 1 - Polynomial.X) * dynatomicPoly fL d ∣
        fL.polyIterate d - Polynomial.X := by
    rw [← prod_dynatomicPoly hfL_deg' hfL_lc (by omega : 1 ≤ d)]
    have h1_mem : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hd_mem : d ∈ (d.divisors.erase 1) :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ h1_mem]
    refine mul_dvd_mul ?_ (Finset.dvd_prod_of_mem _ hd_mem)
    have h1_eq := prod_dynatomicPoly hfL_deg' hfL_lc le_rfl
    rw [Nat.divisors_one, Finset.prod_singleton] at h1_eq
    exact h1_eq ▸ dvd_refl _
  have hβ_d_ne : Polynomial.aeval β (dynatomicPoly fL d) ≠ 0 :=
    aeval_ne_zero_of_separable_mul_dvd hsep_d hmul_dvd hβ_fix
  have hmul := congr_arg (Polynomial.aeval α)
    (mul_genDynatomicPoly_succ hfL_deg' hfL_lc (c - 1) (by omega : 1 ≤ d))
  have hc_eq : c - 1 + 1 = c := by omega
  rw [hc_eq, map_mul, Polynomial.aeval_comp, Polynomial.aeval_comp, hβ_c, hβ_c1] at hmul
  exact mul_left_cancel₀ hβ_d_ne (hmul.trans (mul_one _).symm)

private lemma univ_descend_genDynatomicPoly_dvd {k : ℕ} (hk : 2 ≤ k) (m n c d : ℕ) (hn : 1 ≤ n)
    (hfield :
      let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
      let Lℚ := FractionRing Rℚ
      let fL : Lℚ[X] := (genericPoly ℚ k).map (algebraMap Rℚ Lℚ)
      genDynatomicPoly fL m n ∣ genDynatomicPoly fL c d - 1) :
    ∀ {R : Type*} [CommRing R] {f : R[X]},
      f.natDegree = k → IsUnit f.leadingCoeff →
        genDynatomicPoly f m n ∣ genDynatomicPoly f c d - 1 := by
  let Rℤ := MvPolynomial (Fin (k + 1)) ℤ
  let xk : Rℤ := MvPolynomial.X ⟨k, Nat.lt_succ_self k⟩
  let B := Localization.Away xk
  let K₀ := FractionRing B
  have hxk_nzd : xk ∈ nonZeroDivisors Rℤ :=
    mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _)
  have hinj_B : Function.Injective (algebraMap Rℤ B) :=
    IsLocalization.injective B (Submonoid.powers_le.mpr hxk_nzd)
  have instDom : IsDomain B :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr hxk_nzd)
  let fB : B[X] := (genericPoly ℤ k).map (algebraMap Rℤ B)
  have hfB_deg : fB.natDegree = k := by
    dsimp only [fB]; rw [Polynomial.natDegree_map_eq_of_injective hinj_B, natDegree_genericPoly]
  have hfB_deg' : 2 ≤ fB.natDegree := by omega
  have hfB_lc : IsUnit fB.leadingCoeff := by
    dsimp only [fB]; rw [Polynomial.leadingCoeff_map_of_injective hinj_B, leadingCoeff_genericPoly]
    exact IsLocalization.map_units B ⟨xk, Submonoid.mem_powers _⟩
  let fK₀ : K₀[X] := fB.map (algebraMap B K₀)
  have hfK₀_deg : fK₀.natDegree = k := by
    dsimp only [fK₀]
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _), hfB_deg]
  have hfK₀_deg' : 2 ≤ fK₀.natDegree := by omega
  have hfK₀_lc : IsUnit fK₀.leadingCoeff := by
    dsimp only [fK₀]
    rw [Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact hfB_lc.map _
  let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
  let Lℚ := FractionRing Rℚ
  let gφ : Rℤ →+* Lℚ := (algebraMap Rℚ Lℚ).comp (MvPolynomial.map (Int.castRingHom ℚ))
  have hgφ_xk : IsUnit (gφ xk) := by
    dsimp only [gφ, xk]; rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact IsUnit.mk0 _ (map_ne_zero_of_mem_nonZeroDivisors _
      (FaithfulSMul.algebraMap_injective Rℚ Lℚ)
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _)))
  let φ : B →+* Lℚ := IsLocalization.Away.lift xk hgφ_xk
  have hφ_inj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨⟨z, ⟨_, r, rfl⟩⟩, hxz⟩ := IsLocalization.surj (Submonoid.powers xk) x
    have hmul0 : φ (x * algebraMap Rℤ B (xk ^ r)) = 0 := by rw [map_mul, hx, zero_mul]
    rw [hxz, IsLocalization.Away.lift_eq] at hmul0
    have hz0 : MvPolynomial.map (Int.castRingHom ℚ) z = 0 :=
      (FaithfulSMul.algebraMap_injective Rℚ Lℚ) (hmul0.trans (map_zero _).symm)
    have hz0' : z = 0 :=
      MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        (hz0.trans (map_zero _).symm)
    have hmul_x : x * algebraMap Rℤ B (xk ^ r) = 0 := by rw [hxz, hz0', map_zero]
    exact (mul_eq_zero.mp hmul_x).resolve_right (by
      rw [map_pow]
      exact pow_ne_zero r (IsLocalization.map_units B ⟨xk, Submonoid.mem_powers _⟩).ne_zero)
  let ψ : K₀ →+* Lℚ := IsFractionRing.lift hφ_inj
  have hmap_f : fK₀.map ψ = (genericPoly ℚ k).map (algebraMap Rℚ Lℚ) := by
    dsimp only [fK₀, fB, ψ, φ, gφ]
    rw [Polynomial.map_map, Polynomial.map_map]
    ext i
    simp only [Polynomial.coeff_map, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
      IsLocalization.Away.lift_eq]
    by_cases hi : i ≤ k
    · rw [coeff_genericPoly_of_le ℤ k hi, coeff_genericPoly_of_le ℚ k hi, MvPolynomial.map_X]
    · push Not at hi
      rw [coeff_genericPoly_of_gt ℤ k hi, coeff_genericPoly_of_gt ℚ k hi, map_zero]
  have hdvd_K₀ : genDynatomicPoly fK₀ m n ∣ genDynatomicPoly fK₀ c d - 1 := by
    have hunit := isUnit_leadingCoeff_genDynatomicPoly hfK₀_deg' hfK₀_lc m hn
    have hP0 : genDynatomicPoly fK₀ m n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hunit.ne_zero
    let P₁ := genDynatomicPoly fK₀ m n * Polynomial.C (genDynatomicPoly fK₀ m n).leadingCoeff⁻¹
    have hP₁_monic : P₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hP0
    suffices P₁ ∣ genDynatomicPoly fK₀ c d - 1 from dvd_trans (dvd_mul_right _ _) this
    rw [← Polynomial.map_dvd_map ψ (RingHom.injective ψ) hP₁_monic]
    dsimp only [P₁]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_one,
      genDynatomicPoly_map ψ hfK₀_deg' hfK₀_lc m n,
      genDynatomicPoly_map ψ hfK₀_deg' hfK₀_lc c d, hmap_f]
    exact (Polynomial.isUnit_C.mpr (hunit.inv.map ψ)).mul_right_dvd.mpr hfield
  have hdvd_B : genDynatomicPoly fB m n ∣ genDynatomicPoly fB c d - 1 := by
    have hunit := isUnit_leadingCoeff_genDynatomicPoly hfB_deg' hfB_lc m hn
    let u := IsUnit.unit hunit
    let P₁ := genDynatomicPoly fB m n * Polynomial.C ((u⁻¹ : Bˣ) : B)
    have hP₁_monic : P₁.Monic := by
      dsimp only [P₁]
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact Units.mul_inv u
    suffices P₁ ∣ genDynatomicPoly fB c d - 1 from dvd_trans (dvd_mul_right _ _) this
    rw [← Polynomial.map_dvd_map (algebraMap B K₀)
      (FaithfulSMul.algebraMap_injective B K₀) hP₁_monic]
    dsimp only [P₁]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_one,
      genDynatomicPoly_map (algebraMap B K₀) hfB_deg' hfB_lc m n,
      genDynatomicPoly_map (algebraMap B K₀) hfB_deg' hfB_lc c d]
    exact (Polynomial.isUnit_C.mpr ((u⁻¹).isUnit.map (algebraMap B K₀))).mul_right_dvd.mpr hdvd_K₀
  intro R _ f hf_deg hf_lc
  have hlc_k : IsUnit (f.coeff k) := by
    have hlc_eq : f.coeff k = f.leadingCoeff := by rw [← hf_deg, Polynomial.leadingCoeff]
    rwa [hlc_eq]
  let gev : Rℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Fin (k + 1) ↦ f.coeff i.val
  have hgev_xk : IsUnit (gev xk) := by
    dsimp only [gev, xk]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hlc_k
  let ev : B →+* R := IsLocalization.Away.lift xk hgev_xk
  have hfB_ev : fB.map ev = f := by
    dsimp only [fB, ev, gev]
    rw [Polynomial.map_map]
    ext i
    simp only [Polynomial.coeff_map, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    by_cases hi : i ≤ k
    · rw [coeff_genericPoly_of_le ℤ k hi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    · push Not at hi
      rw [coeff_genericPoly_of_gt ℤ k hi, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
  have hres := Polynomial.map_dvd ev hdvd_B
  rw [Polynomial.map_sub, Polynomial.map_one,
    genDynatomicPoly_map ev hfB_deg' hfB_lc m n,
    genDynatomicPoly_map ev hfB_deg' hfB_lc c d, hfB_ev] at hres
  exact hres

end MainTheoremProof

/-- Main Theorem (Theorem 1.1 / Theorem 3.1): for any polynomial `f ∈ R[X]` of degree at least `2`
with unit leading coefficient and integers `c, m ≥ 0` and `d, n ≥ 1` such that:
(1) `c < m` or `¬ (n ∣ d)`,
(2) `m - (c - 1) ≤ cocore d`, and
(3) `x^n - 1` divides `M_d(x)` in `ℚ[x]`,
the generalized dynatomic polynomial `Φ_{f,m,n}(x)` divides `Φ_{f,c,d}(x) - 1`. -/
theorem genDynatomicPoly_dvd_genDynatomicPoly_sub_one {R : Type*} [CommRing R]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff)
    {c m d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (h1 : c < m ∨ ¬ (n ∣ d)) (h2 : m - (c - 1) ≤ cocore d)
    (h3 : (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    genDynatomicPoly f m n ∣ genDynatomicPoly f c d - 1 :=
  univ_descend_genDynatomicPoly_dvd hf_deg m n c d hn
    (genericField_genDynatomicPoly_dvd_sub_one hf_deg hd hn h1 h2 h3)
    rfl hf_lc

/-- Alternative case of Theorem 1.1 / Theorem 3.1: if `1 < d`, `m + 1 ≤ c`, and `n = 1`, then
`Φ_{f,m,1}(x)` divides `Φ_{f,c,d}(x) - 1`. -/
theorem genDynatomicPoly_dvd_genDynatomicPoly_sub_one_alt {R : Type*} [CommRing R]
    {f : R[X]} (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff)
    {c m d : ℕ} (hd : 1 < d) (hmc : m + 1 ≤ c) :
    genDynatomicPoly f m 1 ∣ genDynatomicPoly f c d - 1 :=
  univ_descend_genDynatomicPoly_dvd hf_deg m 1 c d le_rfl
    (genericField_genDynatomicPoly_dvd_sub_one_alt hf_deg hd hmc)
    rfl hf_lc

/-! ### Section 3.1: Dynamical necklace polynomials and Proposition 3.6 -/

/-- The additive `Ψ`-action on `ℤ{f} = FreeCompositionRing (Multiplicative ℕ)` extending
`[k] • [f^a] = [f^(k * a)]` linearly. -/
noncomputable def addPsiAction (ψ : NecklaceRing ℤ)
    (α : FreeCompositionRing (Multiplicative ℕ)) :
    FreeCompositionRing (Multiplicative ℕ) :=
  ψ.coeff.sum fun k c ↦ c • compRingPowEnd k α

lemma addPsiAction_congr_of_quotEq {m n : ℕ} {ψ₁ ψ₂ : NecklaceRing ℤ}
    (h : toQuotNecklaceRing ℤ m n ψ₁ = toQuotNecklaceRing ℤ m n ψ₂)
    (α : FreeCompositionRing (Multiplicative ℕ)) :
    QuotCompEq m n (addPsiAction ψ₁ α) (addPsiAction ψ₂ α) := by
  have hfactor : ∀ ψ : NecklaceRing ℤ,
      (toQuotCyclicCompRing m n).toNonUnitalRingHom (addPsiAction ψ α) =
        (toQuotNecklaceRing ℤ m n ψ).coeff.sum fun q c ↦
          c • FreeCompositionRing.rename (quotCyclicPowAction m n q)
            (toQuotCyclicCompRing m n α) := by
    intro ψ
    let φ : FreeCompositionRing (Multiplicative ℕ) →+* QuotCyclicCompRing m n :=
      FreeCompositionRing.rename (toQuotCyclicMonoid m n)
    change φ (ψ.coeff.sum fun k c ↦ c • compRingPowEnd k α) = _
    rw [map_finsuppSum]
    have hmap : (toQuotNecklaceRing ℤ m n ψ).coeff =
        ψ.coeff.mapDomain (toQuotNecklaceMonoid m n) := rfl
    rw [hmap, Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
    refine Finsupp.sum_congr fun k _ ↦ ?_
    rw [map_zsmul]
    congr 1
    change FreeCompositionRing.rename (toQuotCyclicMonoid m n)
        (FreeCompositionRing.map (cyclicPowEnd k) α) =
      FreeCompositionRing.rename (quotCyclicPowAction m n (toQuotNecklaceMonoid m n k))
        (FreeCompositionRing.map (toQuotCyclicMonoid m n) α)
    rw [FreeCompositionRing.map_def, FreeCompositionRing.map_def,
      FreeCompositionRing.rename_rename, FreeCompositionRing.rename_rename]
    exact congr_arg (fun fn ↦ FreeCompositionRing.rename fn α)
      (funext fun y ↦ toQuotCyclicMonoid_cyclicPowEnd m n k y)
  rw [quotCompEq_def]
  have h1 := hfactor ψ₁
  have h2 := hfactor ψ₂
  rw [h] at h1
  exact h1.trans h2.symm

/-- The `d`-th dynamical necklace polynomial
`M_{f,d}(x) := (1 / d) ∑_{e ∣ d} μ(e) f^{d/e}(x) ∈ K[X]`. -/
noncomputable def dynNecklacePoly {K : Type*} [Field K] (f : K[X]) (d : ℕ) : K[X] :=
  Polynomial.C ((d : K)⁻¹) *
    ∑ e ∈ d.divisors,
      Polynomial.C (ArithmeticFunction.moebius e : K) * f.polyIterate (d / e)

/-- The denominator-cleared `d`-th dynamical necklace polynomial
`∑_{e ∣ d} μ(e) f^{d/e}(x) ∈ R[X]` over any commutative ring `R`. -/
noncomputable def dynNecklacePolyCleared {R : Type*} [CommRing R] (f : R[X]) (d : ℕ) : R[X] :=
  ∑ e ∈ d.divisors,
    Polynomial.C (ArithmeticFunction.moebius e : R) * f.polyIterate (d / e)

lemma C_mul_dynNecklacePoly {K : Type*} [Field K] (f : K[X]) {d : ℕ} (hd_ne : (d : K) ≠ 0) :
    Polynomial.C (d : K) * dynNecklacePoly f d = dynNecklacePolyCleared f d := by
  unfold dynNecklacePoly dynNecklacePolyCleared
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hd_ne, Polynomial.C_1, one_mul]

lemma polyComp_X_addPsiAction_necklaceOp {R : Type*} [CommRing R] (f : R[X]) (d : ℕ) :
    polyComp f Polynomial.X
      (addPsiAction (necklaceOp d) (FreeCompositionRing.gen (Multiplicative.ofAdd 1))) =
      dynNecklacePolyCleared f d := by
  have hadd : ∀ (ψ₁ ψ₂ : NecklaceRing ℤ) (α : FreeCompositionRing (Multiplicative ℕ)),
      addPsiAction (ψ₁ + ψ₂) α = addPsiAction ψ₁ α + addPsiAction ψ₂ α := by
    intro ψ₁ ψ₂ α
    dsimp only [addPsiAction]
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])
  have hsingle : ∀ (k : ℕ) (c : ℤ),
      polyComp f Polynomial.X
        (addPsiAction (MonoidAlgebra.single k c)
          (FreeCompositionRing.gen (Multiplicative.ofAdd 1))) =
        Polynomial.C (c : R) * f.polyIterate k := by
    intro k c
    have h1 : addPsiAction (MonoidAlgebra.single k c)
        (FreeCompositionRing.gen (Multiplicative.ofAdd 1)) =
        c • compRingPowEnd k (FreeCompositionRing.gen (Multiplicative.ofAdd 1)) := by
      dsimp only [addPsiAction]
      rw [MonoidAlgebra.coeff_single]
      exact Finsupp.sum_single_index (by simp)
    have h2 : compRingPowEnd k (FreeCompositionRing.gen (Multiplicative.ofAdd 1)) =
        FreeCompositionRing.gen (Multiplicative.ofAdd k) := by
      change FreeCompositionRing.map (cyclicPowEnd k)
        (FreeCompositionRing.gen (Multiplicative.ofAdd 1)) = _
      rw [FreeCompositionRing.map_def, FreeCompositionRing.rename_gen]
      change FreeCompositionRing.gen (Multiplicative.ofAdd (k * 1)) = _
      simp
    have h3 : c • FreeCompositionRing.gen (Multiplicative.ofAdd k) =
        FreeCompositionRing.C c * FreeCompositionRing.gen (Multiplicative.ofAdd k) :=
      FreeCompositionRing.smul_eq_C_mul c _
    have hc_val : polyComp f Polynomial.X (FreeCompositionRing.C c) = Polynomial.C (c : R) := by
      dsimp only [polyComp]
      rw [FreeCompositionRing.evalAction_C, ← map_intCast (Polynomial.C (R := R)) c]
    rw [h1, h2, h3, polyComp_mul, polyComp_gen, hc_val]; simp
  have hneck : necklaceOp d =
      ∑ e ∈ d.divisors, MonoidAlgebra.single (d / e) (ArithmeticFunction.moebius e) := rfl
  rw [hneck]
  dsimp only [dynNecklacePolyCleared]
  induction d.divisors using Finset.induction_on with
  | empty => simp [addPsiAction]
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he, hadd, polyComp_add, hsingle, ih]

/-- Proposition 3.6 (denominator-cleared form over any commutative ring `R`): if `1 ≤ n`, `1 ≤ d`,
`m ≤ cocore d`, and `x^n - 1` divides `M_d(x)` in `ℚ[x]`, then `f^{m+n}(x) - f^m(x)` divides
`∑_{e ∣ d} μ(e) f^{d/e}(x)`. -/
theorem iterate_sub_dvd_dynNecklacePolyCleared {R : Type*} [CommRing R] (f : R[X])
    {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : m ≤ cocore d)
    (hdvd : (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    f.polyIterate (m + n) - f.polyIterate m ∣ dynNecklacePolyCleared f d := by
  have h0 : toQuotNecklaceRing ℤ m n (necklaceOp d) = toQuotNecklaceRing ℤ m n 0 := by
    rw [map_zero]; exact necklaceOp_quot_eq_zero hn hd hm hdvd
  have hcongr := addPsiAction_congr_of_quotEq h0 (FreeCompositionRing.gen (Multiplicative.ofAdd 1))
  have hzero : addPsiAction (0 : NecklaceRing ℤ)
      (FreeCompositionRing.gen (Multiplicative.ofAdd 1)) = 0 := by simp [addPsiAction]
  rw [hzero] at hcongr
  have hdvd' := polyComp_congr_of_quotCompEq f Polynomial.X hcongr
  rwa [polyComp_X_addPsiAction_necklaceOp, polyComp_zero, sub_zero] at hdvd'

/-- Proposition 3.6: if `1 ≤ n`, `1 ≤ d`, `(d : K) ≠ 0`, `m ≤ cocore d`, and `x^n - 1` divides
`M_d(x)` in `ℚ[x]`, then `f^{m+n}(x) - f^m(x)` divides `M_{f,d}(x)`. (Here `(d : K) ≠ 0`
guards the `1 / d` factor in `dynNecklacePoly`; see `iterate_sub_dvd_dynNecklacePolyCleared` for
the characteristic-free denominator-cleared version over any commutative ring.) -/
theorem iterate_sub_dvd_dynNecklacePoly {K : Type*} [Field K] (f : K[X])
    {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hd_ne : (d : K) ≠ 0) (hm : m ≤ cocore d)
    (hdvd : (Polynomial.X ^ n - 1 : ℚ[X]) ∣ necklacePoly d) :
    f.polyIterate (m + n) - f.polyIterate m ∣ dynNecklacePoly f d := by
  have hcle := iterate_sub_dvd_dynNecklacePolyCleared f hn hd hm hdvd
  rw [← C_mul_dynNecklacePoly f hd_ne] at hcle
  have hmul : Polynomial.C ((d : K)⁻¹) * (Polynomial.C (d : K) * dynNecklacePoly f d) =
      dynNecklacePoly f d := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, Polynomial.C_1, one_mul]
  rw [← hmul]
  exact dvd_mul_of_dvd_right hcle _

/-! ### Example 3.3: Quadratic family `f_a(x) = x^2 + a` at `d = 6` -/

section ExampleSix

private lemma quadPoly_deg_lc {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (Polynomial.X ^ 2 + Polynomial.C a).natDegree = 2 ∧
      (Polynomial.X ^ 2 + Polynomial.C a).Monic := by
  refine ⟨?_, Polynomial.monic_X_pow_add
    (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega)))⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 2
  · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; omega

private lemma moebius_values_six :
    ArithmeticFunction.moebius 1 = 1 ∧
      ArithmeticFunction.moebius 2 = -1 ∧
      ArithmeticFunction.moebius 3 = -1 ∧
      ArithmeticFunction.moebius 6 = 1 := by
  have hm1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have hm2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hm3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hm6 : ArithmeticFunction.moebius 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 3),
      hm2, hm3]
    norm_num
  exact ⟨hm1, hm2, hm3, hm6⟩

private lemma X_pow_three_mul_sub_mod_sq (m : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) ^ 2 ∣
      (Polynomial.X ^ (3 * m) - 1) - Polynomial.C (m : ℚ) * (Polynomial.X ^ 3 - 1) := by
  set u : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hu_cube : Polynomial.X ^ 3 - 1 = (Polynomial.X - 1) * u := by dsimp only [u]; ring
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (Polynomial.X ^ (3 * (m + 1)) - 1 : ℚ[X]) -
        Polynomial.C ((m + 1 : ℕ) : ℚ) * (Polynomial.X ^ 3 - 1) =
        Polynomial.X ^ 3 * ((Polynomial.X ^ (3 * m) - 1) -
          Polynomial.C (m : ℚ) * (Polynomial.X ^ 3 - 1)) +
        Polynomial.C (m : ℚ) * (Polynomial.X ^ 3 - 1) ^ 2 := by
      have hpow : (Polynomial.X : ℚ[X]) ^ (3 * (m + 1)) =
          Polynomial.X ^ 3 * Polynomial.X ^ (3 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_right ih _) ?_
    rw [hu_cube, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private lemma dynatomicPoly_quad_two (a : ℚ) :
    dynatomicPoly (Polynomial.X ^ 2 + Polynomial.C a) 2 =
      Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (a + 1) := by
  set f : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C a
  obtain ⟨hf_deg, hf_monic⟩ := quadPoly_deg_lc a
  have hf_deg' : 2 ≤ f.natDegree := by dsimp only [f]; omega
  have hf_lc : IsUnit f.leadingCoeff := by
    dsimp only [f]; rw [Polynomial.Monic] at hf_monic; rw [hf_monic]; exact isUnit_one
  have hmul := dynatomicNegProd_mul_dynatomicPoly hf_deg' hf_lc (by omega : 1 ≤ 2)
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  obtain ⟨hmoeb1, hmoeb2, _, _⟩ := moebius_values_six
  have h1m1 : (1 : ℤ) ≠ -1 := by decide
  have hm11 : (-1 : ℤ) ≠ 1 := by decide
  have hneg : dynatomicNegProd f 2 = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a := by
    change (∏ e ∈ (2 : ℕ).divisors with ArithmeticFunction.moebius e = -1,
      (f.polyIterate (2 / e) - Polynomial.X)) = _
    rw [hdiv2, Finset.filter_insert, Finset.filter_singleton, hmoeb1, hmoeb2]
    simp only [h1m1, ↓reduceIte, Finset.prod_singleton, Nat.reduceDiv, Polynomial.polyIterate_one]
    dsimp only [f]; ring
  have hpos : dynatomicPosProd f 2 =
      (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a) *
        (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (a + 1)) := by
    change (∏ e ∈ (2 : ℕ).divisors with ArithmeticFunction.moebius e = 1,
      (f.polyIterate (2 / e) - Polynomial.X)) = _
    rw [hdiv2, Finset.filter_insert, Finset.filter_singleton, hmoeb1, hmoeb2]
    simp only [hm11, ↓reduceIte]
    rw [Finset.prod_insert (by simp), Finset.prod_empty, mul_one, Nat.div_one,
      Polynomial.polyIterate_succ, Polynomial.polyIterate_one]
    dsimp only [f]
    simp only [Polynomial.add_comp, Polynomial.X_pow_comp, Polynomial.C_comp, map_add, map_one]
    ring
  rw [hneg, hpos] at hmul
  have hmonic_neg : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a : ℚ[X]).Monic := by
    have heq : Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a =
        Polynomial.X ^ 2 + (Polynomial.C a - Polynomial.X) := by ring
    rw [heq]
    refine Polynomial.monic_X_pow_add
      (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega))
    · rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (by omega)
  exact mul_left_cancel₀ hmonic_neg.ne_zero hmul

private lemma dynatomicProd_quad_six {R : Type*} [CommRing R] (a : R) :
    let f : R[X] := Polynomial.X ^ 2 + Polynomial.C a
    dynatomicNegProd f 6 =
      (f.polyIterate 3 - Polynomial.X) * (f.polyIterate 2 - Polynomial.X) ∧
    dynatomicPosProd f 6 =
      (f.polyIterate 6 - Polynomial.X) * (f.polyIterate 1 - Polynomial.X) := by
  dsimp only
  set f : R[X] := Polynomial.X ^ 2 + Polynomial.C a
  have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  obtain ⟨hm1, hm2, hm3, hm6⟩ := moebius_values_six
  have h1m1 : (1 : ℤ) ≠ -1 := by decide
  have hm11 : (-1 : ℤ) ≠ 1 := by decide
  constructor
  · change (∏ e ∈ (6 : ℕ).divisors with ArithmeticFunction.moebius e = -1,
      (f.polyIterate (6 / e) - Polynomial.X)) = _
    rw [hdiv6, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
      Finset.filter_singleton, hm1, hm2, hm3, hm6]
    simp only [h1m1, ↓reduceIte]
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_empty, mul_one]
  · change (∏ e ∈ (6 : ℕ).divisors with ArithmeticFunction.moebius e = 1,
      (f.polyIterate (6 / e) - Polynomial.X)) = _
    rw [hdiv6, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
      Finset.filter_singleton, hm1, hm2, hm3, hm6]
    simp only [hm11, ↓reduceIte]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]

end ExampleSix

/-- Example 3.3: for `d = 6`, `M_6(x) = (1/6)(x^4 + x^2 - x)(x^2 - 1)` and `cocore 6 = 1`; for the
generic quadratic `f_a(x) = x^2 + a` over `ℚ(a)`, `Φ_{f_a, 2}(x)` does not divide
`Φ_{f_a, 6}(x) - 1`, whereas for `a = -1` and `a = -5/4`, `Φ_{f_a, 0, 2}(x)` divides
`Φ_{f_a, 6}(x) - 1`. -/
theorem example_poly_six_quadratic :
    necklacePoly 6 =
      Polynomial.C (1 / 6 : ℚ) * (Polynomial.X ^ 4 + Polynomial.X ^ 2 - Polynomial.X) *
        (Polynomial.X ^ 2 - 1) ∧
    cocore 6 = 1 ∧
    (let fa : (RatFunc ℚ)[X] := Polynomial.X ^ 2 + Polynomial.C RatFunc.X;
      ¬ (dynatomicPoly fa 2 ∣ dynatomicPoly fa 6 - 1)) ∧
    (genDynatomicPoly (Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ)) 0 2 ∣
      dynatomicPoly (Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ)) 6 - 1) ∧
    (genDynatomicPoly (Polynomial.X ^ 2 + Polynomial.C (-5 / 4 : ℚ)) 0 2 ∣
      dynatomicPoly (Polynomial.X ^ 2 + Polynomial.C (-5 / 4 : ℚ)) 6 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Polynomial.C ((6 : ℚ)⁻¹) *
        ∑ e ∈ (6 : ℕ).divisors,
          Polynomial.C (ArithmeticFunction.moebius e : ℚ) * Polynomial.X ^ (6 / e) = _
    have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    obtain ⟨hm1, hm2, hm3, hm6⟩ := moebius_values_six
    rw [hdiv6, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hm1, hm2, hm3, hm6]
    norm_num; ring
  · have hsf : Squarefree (6 : ℕ) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hle : p * p ≤ 6 := Nat.le_of_dvd (by decide) hp2
      have hp2' := hp.two_le
      have hp6 : p ≤ 6 := by nlinarith
      interval_cases p <;> omega
    have hcore : core 6 = 6 :=
      dvd_antisymm (core_dvd 6)
        ((UniqueFactorizationMonoid.dvd_radical_iff hsf.isRadical (by omega)).mpr (dvd_refl 6))
    change 6 / core 6 = 1
    rw [hcore]
  · dsimp only
    intro hdvd
    let fpoly : (ℚ[X])[X] := Polynomial.X ^ 2 + Polynomial.C Polynomial.X
    obtain ⟨hfpoly_deg, hfpoly_monic⟩ := quadPoly_deg_lc (Polynomial.X : ℚ[X])
    have hfpoly_deg' : 2 ≤ fpoly.natDegree := by dsimp only [fpoly]; omega
    have hfpoly_lc : IsUnit fpoly.leadingCoeff := by
      dsimp only [fpoly]; rw [Polynomial.Monic] at hfpoly_monic; rw [hfpoly_monic]; exact isUnit_one
    have hmap_fa : fpoly.map (algebraMap ℚ[X] (RatFunc ℚ)) =
        Polynomial.X ^ 2 + Polynomial.C RatFunc.X := by
      dsimp only [fpoly]; simp [RatFunc.algebraMap_X]
    rw [← hmap_fa, ← dynatomicPoly_map _ hfpoly_deg' hfpoly_lc 2,
      ← dynatomicPoly_map _ hfpoly_deg' hfpoly_lc 6,
      ← Polynomial.map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← Polynomial.map_sub,
      Polynomial.map_dvd_map _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))
        (monic_dynatomicPoly hfpoly_deg' hfpoly_monic (by omega))] at hdvd
    let ev0 : ℚ[X] →+* ℚ := Polynomial.evalRingHom 0
    have hdvd0 := Polynomial.map_dvd ev0 hdvd
    rw [Polynomial.map_sub, Polynomial.map_one,
      dynatomicPoly_map ev0 hfpoly_deg' hfpoly_lc 2,
      dynatomicPoly_map ev0 hfpoly_deg' hfpoly_lc 6] at hdvd0
    have hfpoly_ev0 : fpoly.map ev0 = (Polynomial.X ^ 2 + Polynomial.C (0 : ℚ)) := by
      dsimp only [fpoly, ev0]; simp
    rw [hfpoly_ev0] at hdvd0
    set f0 : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (0 : ℚ)
    have hf0_eq : f0 = Polynomial.X ^ 2 := by simp [f0]
    have hf0_deg : f0.natDegree = 2 := by rw [hf0_eq, Polynomial.natDegree_X_pow]
    have hf0_lc : IsUnit f0.leadingCoeff := by
      rw [hf0_eq, Polynomial.leadingCoeff_X_pow]; exact isUnit_one
    have hphi2 : dynatomicPoly f0 2 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
      simpa [f0] using dynatomicPoly_quad_two (0 : ℚ)
    rw [hphi2] at hdvd0
    have hmul6 := dynatomicNegProd_mul_dynatomicPoly (hf0_deg ▸ le_rfl) hf0_lc (by omega : 1 ≤ 6)
    obtain ⟨hneg6, hpos6⟩ := dynatomicProd_quad_six (0 : ℚ)
    have hiter : ∀ k : ℕ, f0.polyIterate k = Polynomial.X ^ (2 ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Polynomial.polyIterate_succ, ih, hf0_eq, Polynomial.X_pow_comp, ← pow_mul, ← pow_succ]
    rw [hiter 3, hiter 2] at hneg6
    rw [hiter 6, hiter 1] at hpos6
    have hdvd_neg : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) ∣ dynatomicNegProd f0 6 := by
      rw [hneg6]; refine dvd_mul_of_dvd_right ⟨Polynomial.X ^ 2 - Polynomial.X, ?_⟩ _; ring
    have hdvd_sq : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) ^ 2 ∣
        dynatomicPosProd f0 6 - dynatomicNegProd f0 6 := by
      rw [sq, ← hmul6,
        show dynatomicNegProd f0 6 * dynatomicPoly f0 6 - dynatomicNegProd f0 6 =
          dynatomicNegProd f0 6 * (dynatomicPoly f0 6 - 1) by ring]
      exact mul_dvd_mul hdvd_neg hdvd0
    rw [hpos6, hneg6] at hdvd_sq
    set u : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    have hrem_dvd : u ^ 2 ∣
        ((Polynomial.X ^ (2 ^ 6) - Polynomial.X) * (Polynomial.X ^ (2 ^ 1) - Polynomial.X) -
          (Polynomial.X ^ (2 ^ 3) - Polynomial.X) * (Polynomial.X ^ (2 ^ 2) - Polynomial.X)) -
        (-60 : ℚ[X]) * u := by
      have hid :
          ((Polynomial.X ^ (2 ^ 6) - Polynomial.X : ℚ[X]) *
              (Polynomial.X ^ (2 ^ 1) - Polynomial.X) -
            (Polynomial.X ^ (2 ^ 3) - Polynomial.X) *
              (Polynomial.X ^ (2 ^ 2) - Polynomial.X)) - (-60 : ℚ[X]) * u =
          Polynomial.X ^ 2 * (Polynomial.X - 1) *
            ((Polynomial.X ^ (3 * 21) - 1) - Polynomial.C ((21 : ℕ) : ℚ) * (Polynomial.X ^ 3 - 1)) +
          Polynomial.X ^ 3 * (Polynomial.X ^ 3 - 1) *
            ((Polynomial.X ^ (3 * 2) - 1) - Polynomial.C ((2 : ℕ) : ℚ) * (Polynomial.X ^ 3 - 1)) +
          (-2 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 7 - 2 * Polynomial.X ^ 6 +
            20 * Polynomial.X ^ 2 - 60 * Polynomial.X + 60) * u ^ 2 := by
        dsimp only [u]; simp only [Nat.cast_ofNat, Polynomial.C_ofNat]; norm_num; ring
      rw [hid]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right (X_pow_three_mul_sub_mod_sq 21) _)
          (dvd_mul_of_dvd_right (X_pow_three_mul_sub_mod_sq 2) _))
        (dvd_mul_left _ _)
    have hlin_dvd : u ^ 2 ∣ (-60 : ℚ[X]) * u := by simpa using dvd_sub hdvd_sq hrem_dvd
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hev := congr_arg (Polynomial.eval (0 : ℚ)) h0; simp [u] at hev
    rw [sq] at hlin_dvd
    have hdvd1 : u ∣ (-60 : ℚ[X]) := (mul_dvd_mul_iff_right hu_ne).mp hlin_dvd
    have hne0 : (-60 : ℚ[X]) ≠ 0 := fun h0 ↦ by
      have hev := congr_arg (Polynomial.eval (0 : ℚ)) h0; simp at hev
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd1 hne0
    have hu_deg : u.natDegree = 2 := by
      dsimp only [u]
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_X_pow, ← Polynomial.C_1, Polynomial.natDegree_add_C,
          Polynomial.natDegree_X]; omega
    have hlin_deg : (-60 : ℚ[X]).natDegree ≤ 1 := by simp
    omega
  · rw [genDynatomicPoly_zero]
    set f : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (-1 : ℚ)
    obtain ⟨hf_deg, hf_monic⟩ := quadPoly_deg_lc (-1 : ℚ)
    have hf_deg' : 2 ≤ f.natDegree := by dsimp only [f]; omega
    have hf_lc : IsUnit f.leadingCoeff := by
      dsimp only [f]; rw [Polynomial.Monic] at hf_monic; rw [hf_monic]; exact isUnit_one
    have hphi2 : dynatomicPoly f 2 = Polynomial.X * (Polynomial.X + 1) := by
      have h := dynatomicPoly_quad_two (-1 : ℚ); dsimp only [f]; rw [h]; norm_num; ring
    rw [hphi2]
    have hmul6 := dynatomicNegProd_mul_dynatomicPoly hf_deg' hf_lc (by omega : 1 ≤ 6)
    obtain ⟨hneg6, hpos6⟩ := dynatomicProd_quad_six (-1 : ℚ)
    have hf1 : f.polyIterate 1 = Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.polyIterate_one]; dsimp only [f]; simp [sub_eq_add_neg]
    have hf2 : f.polyIterate 2 = (Polynomial.X ^ 2 - 1) ^ 2 - 1 := by
      rw [Polynomial.polyIterate_succ, hf1]; dsimp only [f]; simp [sub_eq_add_neg]
    have hf3 : f.polyIterate 3 = ((Polynomial.X ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 := by
      rw [Polynomial.polyIterate_succ, hf2]; dsimp only [f]; simp [sub_eq_add_neg]
    have hf6 : f.polyIterate 6 = (f.polyIterate 3).comp (f.polyIterate 3) := by
      rw [← Polynomial.polyIterate_add]
    have hf2_sub : f.polyIterate 2 - Polynomial.X =
        (Polynomial.X * (Polynomial.X + 1)) * (Polynomial.X ^ 2 - Polynomial.X - 1) := by
      rw [hf2]; ring
    let Rneg : ℚ[X] := (f.polyIterate 3 - Polynomial.X) * (Polynomial.X ^ 2 - Polynomial.X - 1)
    have hneg_fac : dynatomicNegProd f 6 = (Polynomial.X * (Polynomial.X + 1)) * Rneg := by
      rw [hneg6, hf2_sub]; dsimp only [Rneg]; ring
    have hcop_lin : IsCoprime (Polynomial.X : ℚ[X]) (Polynomial.X + 1) := ⟨-1, 1, by ring⟩
    obtain ⟨Rpos, hpos_fac⟩ : Polynomial.X * (Polynomial.X + 1) ∣ dynatomicPosProd f 6 := by
      refine hcop_lin.mul_dvd ?_ ?_
      · rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot.def, hpos6, hf6, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_comp, hf3, hf1]; norm_num
      · rw [← sub_neg_eq_add, ← Polynomial.C_1, ← Polynomial.C_neg, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot.def, hpos6, hf6, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_comp, hf3, hf1]; norm_num
    have hq_ne : (Polynomial.X * (Polynomial.X + 1) : ℚ[X]) ≠ 0 := fun h0 ↦ by
      have hev := congr_arg (Polynomial.eval (1 : ℚ)) h0; simp at hev
    have hcancel1 : (dynatomicPoly f 6 - 1) * Rneg = Rpos - Rneg := by
      apply mul_left_cancel₀ hq_ne
      calc (Polynomial.X * (Polynomial.X + 1)) * ((dynatomicPoly f 6 - 1) * Rneg)
          = dynatomicNegProd f 6 * (dynatomicPoly f 6 - 1) := by rw [hneg_fac]; ring
        _ = dynatomicPosProd f 6 - dynatomicNegProd f 6 := by rw [mul_sub, mul_one, hmul6]
        _ = (Polynomial.X * (Polynomial.X + 1)) * (Rpos - Rneg) := by rw [hpos_fac, hneg_fac]; ring
    have hRneg0 : Rneg.eval 0 = 1 := by dsimp only [Rneg]; rw [hf3]; norm_num
    have hRneg1 : Rneg.eval (-1) = 1 := by dsimp only [Rneg]; rw [hf3]; norm_num
    have hcop : IsCoprime (Polynomial.X * (Polynomial.X + 1) : ℚ[X]) Rneg := by
      refine IsCoprime.mul_left ?_ ?_
      · refine Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have hdvd0 : Polynomial.X - Polynomial.C (0 : ℚ) ∣ Rneg := by simpa using hdvd
        have hev := Polynomial.IsRoot.def.mp ((Polynomial.dvd_iff_isRoot (R := ℚ)).mp hdvd0)
        rw [hRneg0] at hev; norm_num at hev
      · have hirr : Irreducible (Polynomial.X + 1 : ℚ[X]) := by
          simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ℚ)
        refine hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have hdvd1 : Polynomial.X - Polynomial.C (-1 : ℚ) ∣ Rneg := by
          simpa [sub_neg_eq_add] using hdvd
        have hev := Polynomial.IsRoot.def.mp ((Polynomial.dvd_iff_isRoot (R := ℚ)).mp hdvd1)
        rw [hRneg1] at hev; norm_num at hev
    refine hcop.dvd_of_dvd_mul_right ?_
    rw [hcancel1]
    have hderiv_pos : (dynatomicPosProd f 6).derivative =
        (Polynomial.X + (Polynomial.X + 1)) * Rpos +
          (Polynomial.X * (Polynomial.X + 1)) * Rpos.derivative := by
      have hd := congr_arg Polynomial.derivative hpos_fac
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_one] at hd
      calc (dynatomicPosProd f 6).derivative
          = (1 * (Polynomial.X + 1) + Polynomial.X * (1 + 0)) * Rpos +
              Polynomial.X * (Polynomial.X + 1) * Rpos.derivative := hd
        _ = (Polynomial.X + (Polynomial.X + 1)) * Rpos +
              (Polynomial.X * (Polynomial.X + 1)) * Rpos.derivative := by ring
    have hderiv_pos' : (dynatomicPosProd f 6).derivative =
        ((f.polyIterate 3).derivative.comp (f.polyIterate 3) * (f.polyIterate 3).derivative - 1) *
          (f.polyIterate 1 - Polynomial.X) +
        (f.polyIterate 6 - Polynomial.X) * ((f.polyIterate 1).derivative - 1) := by
      rw [hpos6, Polynomial.derivative_mul, Polynomial.derivative_sub, hf6,
        Polynomial.derivative_comp, Polynomial.derivative_X, Polynomial.derivative_sub,
        Polynomial.derivative_X]; ring
    have hf3_deriv : (f.polyIterate 3).derivative =
        (2 * f.polyIterate 2) * ((2 * f.polyIterate 1) * (2 * Polynomial.X)) := by
      have hf_d : f.derivative = 2 * Polynomial.X := by
        dsimp only [f]; rw [Polynomial.derivative_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_C]; norm_num; rw [map_ofNat]
      have h2c : ∀ p : ℚ[X], (2 : ℚ[X]).comp p = 2 := fun p ↦ Polynomial.C_comp
      rw [Polynomial.polyIterate_succ, Polynomial.derivative_comp, Polynomial.polyIterate_succ,
        Polynomial.derivative_comp, Polynomial.polyIterate_one, hf_d]
      simp only [Polynomial.mul_comp, Polynomial.X_comp, h2c]; ring
    have hRpos_ev : ∀ x : ℚ, x = 0 ∨ x = -1 → Rpos.eval x = 1 := by
      intro x hx
      have h1 := congr_arg (Polynomial.eval x) (hderiv_pos.symm.trans hderiv_pos')
      rw [hf3_deriv] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_comp, hf6, hf3, hf2, hf1] at h1
      rcases hx with rfl | rfl <;> (norm_num at h1; linarith)
    refine hcop_lin.mul_dvd ?_ ?_
    · rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot.def, Polynomial.eval_sub, hRpos_ev 0 (Or.inl rfl), hRneg0, sub_self]
    · rw [← sub_neg_eq_add, ← Polynomial.C_1, ← Polynomial.C_neg, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot.def, Polynomial.eval_sub, hRpos_ev (-1) (Or.inr rfl), hRneg1, sub_self]
  · rw [genDynatomicPoly_zero]
    set f : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (-5 / 4 : ℚ)
    obtain ⟨hf_deg, hf_monic⟩ := quadPoly_deg_lc (-5 / 4 : ℚ)
    have hf_deg' : 2 ≤ f.natDegree := by dsimp only [f]; omega
    have hf_lc : IsUnit f.leadingCoeff := by
      dsimp only [f]; rw [Polynomial.Monic] at hf_monic; rw [hf_monic]; exact isUnit_one
    set q : ℚ[X] := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (-1 / 4 : ℚ)
    have hphi2 : dynatomicPoly f 2 = q := by
      have h := dynatomicPoly_quad_two (-5 / 4 : ℚ); dsimp only [f, q]; rw [h]; norm_num
    rw [hphi2]
    have hq_sep : q.Separable := by
      rw [Polynomial.separable_def']
      have hderiv : q.derivative = 2 * Polynomial.X + 1 := by
        dsimp only [q]
        rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_X, Polynomial.derivative_C]
        norm_num; rw [map_ofNat]
      rw [hderiv]
      refine ⟨-2, Polynomial.X + Polynomial.C (1 / 2 : ℚ), ?_⟩
      dsimp only [q]
      have h4 : Polynomial.C (1 / 4 : ℚ) + Polynomial.C (1 / 4 : ℚ) = Polynomial.C (1 / 2 : ℚ) := by
        rw [← Polynomial.C_add]; congr 1; norm_num
      have h2 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
        rw [← Polynomial.C_ofNat 2, ← Polynomial.C_mul]; norm_num
      rw [show Polynomial.C (-1 / 4 : ℚ) = -Polynomial.C (1 / 4 : ℚ) by
        rw [← Polynomial.C_neg]; congr 1; norm_num]
      linear_combination (Polynomial.X + 1) * h2 + h4
    have hmul6 := dynatomicNegProd_mul_dynatomicPoly hf_deg' hf_lc (by omega : 1 ≤ 6)
    obtain ⟨hneg6, hpos6⟩ := dynatomicProd_quad_six (-5 / 4 : ℚ)
    let g1 : ℚ[X] := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (-5 / 4 : ℚ)
    have hf2_fact : f.polyIterate 2 - Polynomial.X = q * g1 := by
      rw [Polynomial.polyIterate_succ, Polynomial.polyIterate_one]
      dsimp only [f, q, g1]
      simp only [Polynomial.add_comp, Polynomial.X_pow_comp, Polynomial.C_comp]
      have h5 : Polynomial.C (-5 / 4 : ℚ) = -5 * Polynomial.C (1 / 4 : ℚ) := by
        rw [show (-5 / 4 : ℚ) = (-5 : ℚ) * (1 / 4 : ℚ) by norm_num, Polynomial.C_mul]
        simp only [Polynomial.C_neg, Polynomial.C_ofNat]
      have h4 : Polynomial.C (1 / 4 : ℚ) * 4 = 1 := by
        rw [← Polynomial.C_ofNat 4, ← Polynomial.C_mul]; norm_num
      rw [show Polynomial.C (-1 / 4 : ℚ) = -Polynomial.C (1 / 4 : ℚ) by
        rw [← Polynomial.C_neg]; congr 1; norm_num, h5]
      linear_combination (-Polynomial.X ^ 2 + Polynomial.X + 5 * Polynomial.C (1 / 4 : ℚ)) * h4
    set h : ℚ[X] := f.polyIterate 2
    obtain ⟨S, hS_eq⟩ : h - Polynomial.X ∣ h.comp h - h := by
      have hsub : h.comp h - h = h.comp h - h.comp Polynomial.X := by rw [Polynomial.comp_X]
      rw [hsub]; exact sub_dvd_comp_sub_comp h h Polynomial.X
    have hT_eq : h.comp (h.comp h) - h.comp h = (h.comp h - h) * S.comp h := by
      have hT := congr_arg (fun p ↦ p.comp h) hS_eq
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.comp_assoc, Polynomial.X_comp] at hT
      exact hT
    let R3 : ℚ[X] := 1 + S + S * S.comp h
    have hf6_eq : f.polyIterate 6 - Polynomial.X = q * (g1 * R3) := by
      have h6 : f.polyIterate 6 = h.comp (h.comp h) := by
        dsimp only [h]
        rw [show 6 = 2 + (2 + 2) from rfl, Polynomial.polyIterate_add, Polynomial.polyIterate_add]
      have hsplit : h.comp (h.comp h) - Polynomial.X =
          (h.comp (h.comp h) - h.comp h) + (h.comp h - h) + (h - Polynomial.X) := by ring
      rw [h6, hsplit, hT_eq, hS_eq]
      have hfac : (h - Polynomial.X) * S * S.comp h + (h - Polynomial.X) * S + (h - Polynomial.X) =
          (h - Polynomial.X) * R3 := by dsimp only [R3]; ring
      rw [hfac]; dsimp only [h]; rw [hf2_fact, mul_assoc]
    let D1 : ℚ[X] := (f.polyIterate 3 - Polynomial.X) * g1
    have hcancel : D1 * (dynatomicPoly f 6 - 1) =
        g1 * R3 * (f.polyIterate 1 - Polynomial.X) - D1 := by
      apply mul_left_cancel₀ hq_sep.ne_zero
      have h1 : q * (D1 * (dynatomicPoly f 6 - 1)) =
          dynatomicNegProd f 6 * (dynatomicPoly f 6 - 1) := by
        rw [hneg6, hf2_fact]; dsimp only [D1]; ring
      have h2 : q * (g1 * R3 * (f.polyIterate 1 - Polynomial.X) - D1) =
          dynatomicPosProd f 6 - dynatomicNegProd f 6 := by
        rw [hpos6, hneg6, hf6_eq, hf2_fact]; dsimp only [D1]; ring
      rw [h1, h2, mul_sub, mul_one, hmul6]
    refine dvd_of_separable_of_aeval_eq_zero hq_sep fun α hα ↦ ?_
    have hα_sq : α ^ 2 = -α + (1 / 4 : AlgebraicClosure ℚ) := by
      dsimp only [q] at hα
      rw [map_add, map_add, Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hα
      norm_num at hα; linear_combination hα
    have hf1_α : Polynomial.aeval α (f.polyIterate 1) = -α - 1 := by
      rw [Polynomial.polyIterate_one]; dsimp only [f]
      rw [map_add, Polynomial.aeval_X_pow, Polynomial.aeval_C, hα_sq]; norm_num; ring
    have hf2_α : Polynomial.aeval α (f.polyIterate 2) = α := by
      rw [Polynomial.polyIterate_succ, Polynomial.aeval_comp, hf1_α]; dsimp only [f]
      rw [map_add, Polynomial.aeval_X_pow, Polynomial.aeval_C]
      calc (-α - 1) ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) (-5 / 4)
          = α ^ 2 + 2 * α + 1 + algebraMap ℚ (AlgebraicClosure ℚ) (-5 / 4) := by ring
        _ = (-α + 1 / 4) + 2 * α + 1 + (-5 / 4) := by rw [hα_sq]; norm_num
        _ = α := by ring
    have hf3_α : Polynomial.aeval α (f.polyIterate 3) = -α - 1 := by
      rw [show 3 = 1 + 2 from rfl, Polynomial.polyIterate_add, Polynomial.aeval_comp, hf2_α, hf1_α]
    have hh_deriv_α : Polynomial.aeval α h.derivative = -1 := by
      dsimp only [h]
      rw [Polynomial.polyIterate_succ, Polynomial.polyIterate_one, Polynomial.derivative_comp]
      have hf_deriv : f.derivative = 2 * Polynomial.X := by
        dsimp only [f]; rw [Polynomial.derivative_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_C]; norm_num; rw [map_ofNat]
      rw [hf_deriv, map_mul, Polynomial.aeval_comp]
      simp only [map_mul, map_ofNat, Polynomial.aeval_X]
      rw [← Polynomial.polyIterate_one (P := f), hf1_α]
      calc 2 * α * (2 * (-α - 1)) = -4 * α ^ 2 - 4 * α := by ring
        _ = -4 * (-α + 1 / 4) - 4 * α := by rw [hα_sq]
        _ = -1 := by ring
    have hS_α : Polynomial.aeval α S = -1 := by
      have hderiv := congr_arg Polynomial.derivative hS_eq
      rw [Polynomial.derivative_sub, Polynomial.derivative_comp,
        Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X] at hderiv
      have hev := congr_arg (Polynomial.aeval α) hderiv
      have hh_sub0 : Polynomial.aeval α (h - Polynomial.X) = 0 := by
        rw [map_sub, Polynomial.aeval_X, hf2_α, sub_self]
      rw [map_sub, map_mul, Polynomial.aeval_comp, map_add, map_mul, map_sub, map_one,
        map_mul, hh_sub0, zero_mul, add_zero, hf2_α, hh_deriv_α] at hev
      norm_num at hev; linear_combination hev / 2
    have hT_α : Polynomial.aeval α (S.comp h) = -1 := by
      rw [Polynomial.aeval_comp, hf2_α]; exact hS_α
    have hg1_α : Polynomial.aeval α g1 = -2 * α - 1 := by
      dsimp only [g1]
      rw [map_add, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C, hα_sq]
      norm_num; ring
    have hR3_α : Polynomial.aeval α R3 = 1 := by
      dsimp only [R3]; rw [map_add, map_add, map_one, map_mul, hS_α, hT_α]; norm_num
    rw [map_sub, map_one]
    have hmul_ev := congr_arg (Polynomial.aeval α) hcancel
    dsimp only [D1] at hmul_ev
    simp only [map_sub, map_mul, map_one, Polynomial.aeval_X, hf3_α, hg1_α, hR3_α,
      hf1_α] at hmul_ev
    have hprod2 : (-α - 1 - α) * (-2 * α - 1) = 2 := by
      have hsq2 : (-α - 1 - α) * (-2 * α - 1) = 4 * α ^ 2 + 4 * α + 1 := by ring
      rw [hsq2, hα_sq]; ring
    have hrhs0 : (-2 * α - 1) * 1 * (-α - 1 - α) - 2 = 0 := by
      have hsq2 : (-2 * α - 1) * 1 * (-α - 1 - α) = 4 * α ^ 2 + 4 * α + 1 := by ring
      rw [hsq2, hα_sq]; ring
    rw [hprod2, hrhs0] at hmul_ev
    exact (mul_eq_zero.mp hmul_ev).resolve_left (by norm_num)

end Papers.arxiv_2108_09333
