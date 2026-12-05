module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00078.Jacobian

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Trace

/-!
# Kim Mapping, Banff Quadratic APN List, and Generalized Open Butterflies

Formalizes Sections 4.3–4.4 of `arXiv:2103.00078`
(`ArXiv_final_2.tex`): finite fields $\mathbb{F}_{2^6}$ and
$\mathbb{F}_{2^3}$ with irreducibility proofs and power bases; the 6-bit Kim mapping $\kappa$ and
all 13 Banff quadratic APN functions (via `Papers.arxiv_2103_00078.quadHomogVecFun` and
certified `IsAlmostPerfectNonlinear` proofs); and generalized open butterflies
$\mathsf{H}_{\alpha,\beta}$ over characteristic-$2$ finite fields with $\gcd(3, |K| - 1) = 1$,
proving involutivity of the branch-swapped map and refuting the unswapped one over $\mathbb{F}_8$.

## Main declarations

* $\mathbb{F}_{2^6}$: `Papers.arxiv_2103_00078.kimPrimPoly`, `Papers.arxiv_2103_00078.F64`,
  `Papers.arxiv_2103_00078.irreducible_kimPrimPoly`, `Papers.arxiv_2103_00078.kimAlpha`,
  `Papers.arxiv_2103_00078.f64Basis`, `Papers.arxiv_2103_00078.card_f64` (power basis).
* $\mathbb{F}_{2^3}$: `Papers.arxiv_2103_00078.f8Poly`, `Papers.arxiv_2103_00078.F8`,
  `Papers.arxiv_2103_00078.irreducible_f8Poly`, `Papers.arxiv_2103_00078.f8Gen`,
  `Papers.arxiv_2103_00078.f8Basis`, `Papers.arxiv_2103_00078.card_f8` (power basis).
* Kim/Banff: `Papers.arxiv_2103_00078.kimMapPoly`, `Papers.arxiv_2103_00078.kimMap`,
  `Papers.arxiv_2103_00078.banffPoly`, `Papers.arxiv_2103_00078.banffList`,
  `Papers.arxiv_2103_00078.banffList_four_eq_kimMap`,
  `Papers.arxiv_2103_00078.vecBoolDeg_banffList_le_two`,
  `Papers.arxiv_2103_00078.vecBoolDeg_kimMap_eq_two`,
  `Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_banffList`,
  `Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_kimMap`.
* Butterflies: `Papers.arxiv_2103_00078.cubeInv`, `Papers.arxiv_2103_00078.butterflyRound`,
  `Papers.arxiv_2103_00078.butterflyRoundInv`,
  `Papers.arxiv_2103_00078.openButterfly`, `Papers.arxiv_2103_00078.openButterflyRaw`,
  `Papers.arxiv_2103_00078.openButterfly_involutive`,
  `Papers.arxiv_2103_00078.openButterfly_bijective`,
  `Papers.arxiv_2103_00078.openButterflyRaw_eq_swap_comp_openButterfly`,
  `Papers.arxiv_2103_00078.not_involutive_openButterflyRaw_f8`.

## Source correspondence (`ArXiv_final_2.tex`)

* Sec. 4.3 (``, lines 2662–2920): $\kappa$ (`2665–2668`) and
  $\mathsf{H}_{\alpha,\beta}$ (`2777–2795`, `2853–2855`, `2897–2898`).
* Sec. 4.4 (``, ``, 2921–3065): 13 Banff APN maps (`2956–2984`).

## Formalization notes

* Sec. 4.3 (line 2791) prints $\mathsf{H}_{\alpha,\beta}(x, y) = (T_y^{-1}(x), T_{T_y^{-1}(x)}(y))$
  with $T_y(x) = (x + \alpha y)^3 + \beta y^3$, while lines 2778, 2853–2855, and Fig. 1 (2897–2898)
  assert $\mathsf{H}_{\alpha,\beta}$ is an involution. Over $\mathbb{F}_8$, the unswapped map
  `Papers.arxiv_2103_00078.openButterflyRaw` is not involutive for $\alpha = \mathrm{f8Gen}$
  ($\alpha \neq 0$, $\mathrm{Tr}(\alpha) = 0$) and $\beta \in \{1, \alpha^3 + \alpha^{-1}\}$ at
  $(0, 1)$ (`Papers.arxiv_2103_00078.not_involutive_openButterflyRaw_f8`); swapping the output
  branches yields `Papers.arxiv_2103_00078.openButterfly`, which is involutive for all
  $\alpha, \beta \in K$ (`Papers.arxiv_2103_00078.openButterfly_involutive`).
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset Polynomial BooleanFunction
open scoped BigOperators

section ExplicitFields

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma two_eq_zero_of_algebra_zmod2' (K : Type*) [Ring K] [Algebra (ZMod 2) K] :
    (2 : K) = 0 := by
  rw [← one_add_one_eq_two, ← map_one (algebraMap (ZMod 2) K), ← map_add,
    show (1 + 1 : ZMod 2) = 0 by decide, map_zero]

private lemma add_self_of_algebra_zmod2 {K : Type*} [Ring K] [Algebra (ZMod 2) K] (a : K) :
    a + a = 0 := by
  rw [← two_mul, two_eq_zero_of_algebra_zmod2', zero_mul]

/-- Defining primitive polynomial $X^6 + X^4 + X^3 + X + 1 \in \mathbb{F}_2[X]$ for
$\mathbb{F}_{2^6}$. -/
noncomputable def kimPrimPoly : Polynomial (ZMod 2) :=
  X ^ 6 + X ^ 4 + X ^ 3 + X + 1

lemma kimPrimPoly_def :
    kimPrimPoly = (X ^ 6 + X ^ 4 + X ^ 3 + X + 1 : Polynomial (ZMod 2)) := rfl

lemma natDegree_kimPrimPoly : kimPrimPoly.natDegree = 6 := by
  rw [kimPrimPoly_def]; compute_degree!

lemma monic_kimPrimPoly : kimPrimPoly.Monic := by
  rw [kimPrimPoly_def]; monicity!

lemma kimPrimPoly_ne_zero : kimPrimPoly ≠ 0 := monic_kimPrimPoly.ne_zero

private lemma eval_zmod2_dvd_kimPrimPoly {q : Polynomial (ZMod 2)} (hdvd : q ∣ kimPrimPoly)
    (r : ZMod 2) : q.eval r ≠ 0 := by
  intro hq0
  have h0 : kimPrimPoly.eval r = 0 := by rcases hdvd with ⟨k, hk⟩; rw [hk, eval_mul, hq0, zero_mul]
  have hev : kimPrimPoly.eval r = 1 := by
    rw [kimPrimPoly_def]; simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases r <;> decide
  exact (by decide : (1 : ZMod 2) ≠ 0) (hev.symm.trans h0)

private lemma not_dvd_of_rem {q k r : Polynomial (ZMod 2)}
    (heq : kimPrimPoly = q * k + r) (hr0 : r ≠ 0) (hrdeg : r.natDegree < q.natDegree) :
    ¬ q ∣ kimPrimPoly := by
  intro hdvd
  have hle := natDegree_le_of_dvd
    ((eq_sub_of_add_eq' heq.symm) ▸ dvd_sub hdvd (dvd_mul_right q k)) hr0
  omega

/-- The defining polynomial $X^6 + X^4 + X^3 + X + 1$ of $\mathbb{F}_{2^6}$ is irreducible over
$\mathbb{F}_2$. -/
theorem irreducible_kimPrimPoly : Irreducible kimPrimPoly := by
  have hne1 : kimPrimPoly ≠ 1 := fun h ↦ by
    have hd := congrArg Polynomial.natDegree h
    rw [natDegree_kimPrimPoly, natDegree_one] at hd; omega
  rw [monic_kimPrimPoly.irreducible_iff_lt_natDegree_lt hne1]
  intro q hqm hqdeg hdvd
  rw [natDegree_kimPrimPoly, Finset.mem_Ioc] at hqdeg
  have hq_pos : 0 < q.natDegree := hqdeg.1
  have hq_le : q.natDegree ≤ 3 := hqdeg.2
  have hev0 := eval_zmod2_dvd_kimPrimPoly hdvd 0
  have hev1 := eval_zmod2_dvd_kimPrimPoly hdvd 1
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hsum_fn : ∀ {p : Polynomial (ZMod 2)} {d : ℕ}, p.natDegree = d →
      p = ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i := by
    intro p d hpd
    have hs := p.as_sum_range
    simp_rw [← C_mul_X_pow_eq_monomial] at hs
    rwa [hpd] at hs
  have hlc_fn : ∀ {p : Polynomial (ZMod 2)} {d : ℕ}, p.Monic → p.natDegree = d →
      p.coeff d = 1 := fun hpm hpd ↦ by
    have hm := hpm.leadingCoeff
    rwa [leadingCoeff, hpd] at hm
  interval_cases hd : q.natDegree
  · have hsum := hsum_fn hd
    have hlc := hlc_fn hqm hd
    rw [Finset.sum_range_succ, Finset.sum_range_one, hlc, C.map_one, one_mul, pow_zero, mul_one,
      pow_one] at hsum
    have hc0 : q.coeff 0 = 1 := by
      rw [hsum] at hev0; simp only [eval_add, eval_C, eval_X, add_zero] at hev0
      exact (zmod2_cases (q.coeff 0)).resolve_left hev0
    rw [hsum, hc0] at hev1; simp only [eval_add, eval_X, C.map_one, eval_one] at hev1
    exact hev1 (by decide)
  · have hsum := hsum_fn hd
    have hlc := hlc_fn hqm hd
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hlc, C.map_one,
      one_mul, pow_zero, mul_one, pow_one] at hsum
    have hc0 : q.coeff 0 = 1 := by
      rw [hsum] at hev0
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hev0
      norm_num at hev0
      exact (zmod2_cases (q.coeff 0)).resolve_left hev0
    have hc1 : q.coeff 1 = 1 := by
      rw [hsum, hc0] at hev1
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, one_pow, mul_one,
        C.map_one, eval_one] at hev1
      exact (zmod2_cases (q.coeff 1)).resolve_left fun h ↦ hev1 (by rw [h]; decide)
    have hq_eq : q = X ^ 2 + X + 1 := by rw [hsum, hc0, hc1, C.map_one, one_mul]; ring
    have heq : kimPrimPoly = q * (X ^ 4 + X ^ 3 + X ^ 2 + X) + 1 := by
      rw [kimPrimPoly_def, hq_eq]
      calc (X ^ 6 + X ^ 4 + X ^ 3 + X + 1 : Polynomial (ZMod 2))
          = (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X) + 1 -
              2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) := by ring
        _ = _ := by rw [h2, zero_mul, sub_zero]
    exact not_dvd_of_rem heq one_ne_zero (by rw [natDegree_one, hd]; decide) hdvd
  · have hsum := hsum_fn hd
    have hlc := hlc_fn hqm hd
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hlc, C.map_one, one_mul, pow_zero, mul_one, pow_one] at hsum
    have hc0 : q.coeff 0 = 1 := by
      rw [hsum] at hev0
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hev0
      norm_num at hev0
      exact (zmod2_cases (q.coeff 0)).resolve_left hev0
    have hc12 : q.coeff 2 + q.coeff 1 = 1 := by
      rw [hsum, hc0] at hev1
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, one_pow, mul_one,
        C.map_one, eval_one] at hev1
      rcases zmod2_cases (q.coeff 2) with h2' | h2' <;>
        rcases zmod2_cases (q.coeff 1) with h1' | h1' <;>
        rw [h2', h1'] at hev1 ⊢
      · exact absurd (by decide) hev1
      · decide
      · decide
      · exact absurd (by decide) hev1
    rcases zmod2_cases (q.coeff 2) with hc2 | hc2
    · have hc1 : q.coeff 1 = 1 := by rwa [hc2, zero_add] at hc12
      have hq_eq : q = X ^ 3 + X + 1 := by
        rw [hsum, hc0, hc1, hc2, C.map_zero, zero_mul, C.map_one, one_mul]; ring
      have hrne : (X + 1 : Polynomial (ZMod 2)) ≠ 0 := fun h ↦ by
        have hv := congrArg (eval 0) h; simp at hv
      have hrdeg : (X + 1 : Polynomial (ZMod 2)).natDegree < q.natDegree := by
        rw [hd]; compute_degree!
      exact not_dvd_of_rem (k := X ^ 3) (by rw [kimPrimPoly_def, hq_eq]; ring) hrne hrdeg hdvd
    · have hc1 : q.coeff 1 = 0 := (zmod2_cases (q.coeff 1)).resolve_right fun h1 ↦ by
        rw [hc2, h1] at hc12; exact (by decide : (1 + 1 : ZMod 2) ≠ 1) hc12
      have hq_eq : q = X ^ 3 + X ^ 2 + 1 := by
        rw [hsum, hc0, hc1, hc2, C.map_zero, zero_mul, C.map_one, one_mul]; ring
      have heq : kimPrimPoly = q * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) := by
        rw [kimPrimPoly_def, hq_eq]
        calc (X ^ 6 + X ^ 4 + X ^ 3 + X + 1 : Polynomial (ZMod 2))
            = (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) -
                2 * (X ^ 5 + X ^ 2) := by ring
          _ = _ := by rw [h2, zero_mul, sub_zero]
      have hrne : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ≠ 0 := fun h ↦ by
        have hv := congrArg (eval 0) h; simp at hv
      have hrdeg : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree < q.natDegree := by
        rw [hd]; compute_degree!
      exact not_dvd_of_rem heq hrne hrdeg hdvd

/-- Kernel-certified `Fact (Irreducible kimPrimPoly)` instance for $\mathbb{F}_{2^6}$. -/
scoped instance instFactIrreducibleKimPrimPoly : Fact (Irreducible kimPrimPoly) :=
  ⟨irreducible_kimPrimPoly⟩

/-- Explicit finite field $\mathbb{F}_{2^6} = \mathbb{F}_2[X] / (X^6 + X^4 + X^3 + X + 1)$. -/
abbrev F64 : Type := AdjoinRoot kimPrimPoly

/-- Primitive root $w \in \mathbb{F}_{2^6}$ of $X^6 + X^4 + X^3 + X + 1$. -/
noncomputable def kimAlpha : F64 := AdjoinRoot.root kimPrimPoly

lemma kimAlpha_def : kimAlpha = AdjoinRoot.root kimPrimPoly := rfl

/-- Polynomial $\mathbb{F}_2$-basis $(1, w, w^2, w^3, w^4, w^5)$ of $\mathbb{F}_{2^6}$. -/
noncomputable def f64Basis : Module.Basis (Fin 6) (ZMod 2) F64 :=
  (AdjoinRoot.powerBasis kimPrimPoly_ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim kimPrimPoly_ne_zero).trans natDegree_kimPrimPoly))

lemma f64Basis_apply (i : Fin 6) : f64Basis i = kimAlpha ^ (i : ℕ) := by
  simp [f64Basis, kimAlpha_def]

/-- Finite-type instance on `Papers.arxiv_2103_00078.F64` transported from `Fin 6 → ZMod 2`
via `Papers.arxiv_2103_00078.f64Basis`. -/
noncomputable scoped instance instFintypeF64 : Fintype F64 :=
  Fintype.ofEquiv (Fin 6 → ZMod 2) f64Basis.equivFun.symm.toEquiv

/-- Cardinality $|\mathbb{F}_{2^6}| = 64$. -/
theorem card_f64 : Fintype.card F64 = 64 := by
  rw [Fintype.card_congr f64Basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

lemma kimAlpha_pow_six : kimAlpha ^ 6 = kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1 := by
  have hmk : AdjoinRoot.mk kimPrimPoly kimPrimPoly = 0 := AdjoinRoot.mk_self
  conv_lhs at hmk => rhs; rw [kimPrimPoly_def]
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at hmk
  change kimAlpha ^ 6 + kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1 = 0 at hmk
  have hadd := congrArg (· + (kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1)) hmk
  simp only [zero_add] at hadd
  calc kimAlpha ^ 6
      = kimAlpha ^ 6 + ((kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1) +
          (kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1)) := by
        rw [add_self_of_algebra_zmod2, add_zero]
    _ = (kimAlpha ^ 6 + kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1) +
          (kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1) := by ring
    _ = kimAlpha ^ 4 + kimAlpha ^ 3 + kimAlpha + 1 := hadd

/-- Defining irreducible polynomial $X^3 + X + 1 \in \mathbb{F}_2[X]$ for $\mathbb{F}_{2^3}$. -/
noncomputable def f8Poly : Polynomial (ZMod 2) := X ^ 3 + X + 1

lemma f8Poly_def : f8Poly = (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := rfl

lemma natDegree_f8Poly : f8Poly.natDegree = 3 := by
  rw [f8Poly_def]; compute_degree!

lemma monic_f8Poly : f8Poly.Monic := by
  rw [f8Poly_def]; monicity!

lemma f8Poly_ne_zero : f8Poly ≠ 0 := monic_f8Poly.ne_zero

/-- The polynomial $X^3 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_f8Poly : Irreducible f8Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [natDegree_f8Poly]; decide
  · rw [Polynomial.IsRoot, f8Poly_def] at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> revert hx <;> decide

/-- Kernel-certified `Fact (Irreducible f8Poly)` instance for $\mathbb{F}_{2^3}$. -/
scoped instance instFactIrreducibleF8Poly : Fact (Irreducible f8Poly) := ⟨irreducible_f8Poly⟩

/-- Explicit finite field $\mathbb{F}_{2^3} = \mathbb{F}_2[X] / (X^3 + X + 1)$. -/
abbrev F8 : Type := AdjoinRoot f8Poly

/-- Primitive root $\alpha \in \mathbb{F}_{2^3}$ of $X^3 + X + 1$. -/
noncomputable def f8Gen : F8 := AdjoinRoot.root f8Poly

lemma f8Gen_def : f8Gen = AdjoinRoot.root f8Poly := rfl

/-- Polynomial $\mathbb{F}_2$-basis $(1, \alpha, \alpha^2)$ of $\mathbb{F}_{2^3}$. -/
noncomputable def f8Basis : Module.Basis (Fin 3) (ZMod 2) F8 :=
  (AdjoinRoot.powerBasis f8Poly_ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim f8Poly_ne_zero).trans natDegree_f8Poly))

lemma f8Basis_apply (i : Fin 3) : f8Basis i = f8Gen ^ (i : ℕ) := by
  simp [f8Basis, f8Gen_def]

/-- Finite-type instance on `Papers.arxiv_2103_00078.F8` transported from `Fin 3 → ZMod 2` via
`Papers.arxiv_2103_00078.f8Basis`. -/
noncomputable scoped instance instFintypeF8 : Fintype F8 :=
  Fintype.ofEquiv (Fin 3 → ZMod 2) f8Basis.equivFun.symm.toEquiv

/-- Cardinality $|\mathbb{F}_{2^3}| = 8$. -/
theorem card_f8 : Fintype.card F8 = 8 := by
  rw [Fintype.card_congr f8Basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

lemma f8Gen_ne_zero : f8Gen ≠ 0 := by
  rw [f8Gen_def, ← AdjoinRoot.mk_X]
  refine AdjoinRoot.mk_ne_zero_of_natDegree_lt monic_f8Poly X_ne_zero ?_
  rw [natDegree_X, natDegree_f8Poly]; decide

lemma f8Gen_cube : f8Gen ^ 3 = f8Gen + 1 := by
  have hmk : AdjoinRoot.mk f8Poly f8Poly = 0 := AdjoinRoot.mk_self
  conv_lhs at hmk => rhs; rw [f8Poly_def]
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at hmk
  change f8Gen ^ 3 + f8Gen + 1 = 0 at hmk
  have hadd := congrArg (· + (f8Gen + 1)) hmk
  simp only [zero_add] at hadd
  calc f8Gen ^ 3
      = f8Gen ^ 3 + ((f8Gen + 1) + (f8Gen + 1)) := by rw [add_self_of_algebra_zmod2, add_zero]
    _ = (f8Gen ^ 3 + f8Gen + 1) + (f8Gen + 1) := by ring
    _ = f8Gen + 1 := hadd

lemma trace_f8Gen : Algebra.trace (ZMod 2) F8 f8Gen = 0 := by
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F8 f8Gen
  have hfin : Module.finrank (ZMod 2) F8 = 3 := by
    rw [Module.finrank_eq_card_basis f8Basis, Fintype.card_fin]
  have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hfin, hcard2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htr
  simp only [pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by norm_num] at htr
  have h4 : f8Gen ^ 4 = f8Gen ^ 2 + f8Gen := by
    calc f8Gen ^ 4 = f8Gen * f8Gen ^ 3 := by ring
      _ = f8Gen ^ 2 + f8Gen := by rw [f8Gen_cube]; ring
  have hz : f8Gen + f8Gen ^ 2 + f8Gen ^ 4 = 0 := by
    rw [h4]
    calc f8Gen + f8Gen ^ 2 + (f8Gen ^ 2 + f8Gen)
        = (f8Gen + f8Gen) + (f8Gen ^ 2 + f8Gen ^ 2) := by ring
      _ = 0 := by rw [add_self_of_algebra_zmod2, add_self_of_algebra_zmod2, add_zero]
  rw [hz] at htr
  exact (algebraMap (ZMod 2) F8).injective (htr.trans (map_zero _).symm)

end ExplicitFields

section KimAndBanffDefs

/-- Univariate polynomial representation $\kappa(x) = x^3 + x^{10} + w x^{24}$ of the 6-bit
Kim mapping over $\mathbb{F}_{2^6}$. -/
noncomputable def kimMapPoly (x : F64) : F64 := x ^ 3 + x ^ 10 + kimAlpha * x ^ 24

lemma kimMapPoly_def (x : F64) : kimMapPoly x = x ^ 3 + x ^ 10 + kimAlpha * x ^ 24 := rfl

/-- Vectorial Boolean function $(\mathbb{F}_2^6 \to \mathbb{F}_2^6)$ corresponding to the Kim
mapping $\kappa$ via the power basis `Papers.arxiv_2103_00078.f64Basis`. -/
noncomputable def kimMap : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) :=
  fun x ↦ f64Basis.equivFun (kimMapPoly (f64Basis.equivFun.symm x))

lemma kimMap_def (x : Fin 6 → ZMod 2) :
    kimMap x = f64Basis.equivFun (kimMapPoly (f64Basis.equivFun.symm x)) := rfl

/-- Univariate polynomial representations of the 13 Banff 6-bit quadratic APN functions over
$\mathbb{F}_{2^6}$ (indexed $0 \dots 12$, with index `4` equal to
`Papers.arxiv_2103_00078.kimMapPoly`). -/
noncomputable def banffPoly (i : Fin 13) (x : F64) : F64 :=
  let w := kimAlpha
  match i with
  | 0 => x ^ 3
  | 1 => x ^ 3 + w ^ 11 * x ^ 6 + w * x ^ 9
  | 2 => w * x ^ 5 + x ^ 9 + w ^ 4 * x ^ 17 + w * x ^ 18 + w ^ 4 * x ^ 20 + w * x ^ 24 +
      w ^ 4 * x ^ 34 + w * x ^ 40
  | 3 => w ^ 7 * x ^ 3 + x ^ 5 + w ^ 3 * x ^ 9 + w ^ 4 * x ^ 10 + x ^ 17 + w ^ 6 * x ^ 18
  | 4 => x ^ 3 + x ^ 10 + w * x ^ 24
  | 5 => x ^ 3 + w ^ 17 * x ^ 17 + w ^ 17 * x ^ 18 + w ^ 17 * x ^ 20 + w ^ 17 * x ^ 24
  | 6 => x ^ 3 + w ^ 11 * x ^ 5 + w ^ 13 * x ^ 9 + x ^ 17 + w ^ 11 * x ^ 33 + x ^ 48
  | 7 => w ^ 25 * x ^ 5 + x ^ 9 + w ^ 38 * x ^ 12 + w ^ 25 * x ^ 18 + w ^ 25 * x ^ 36
  | 8 => w ^ 40 * x ^ 5 + w ^ 10 * x ^ 6 + w ^ 62 * x ^ 20 + w ^ 35 * x ^ 33 +
      w ^ 15 * x ^ 34 + w ^ 29 * x ^ 48
  | 9 => w ^ 34 * x ^ 6 + w ^ 52 * x ^ 9 + w ^ 48 * x ^ 12 + w ^ 6 * x ^ 20 +
      w ^ 9 * x ^ 33 + w ^ 23 * x ^ 34 + w ^ 25 * x ^ 40
  | 10 => x ^ 9 + w ^ 4 * x ^ 10 + w ^ 9 * x ^ 12 + w ^ 4 * x ^ 18 + w ^ 9 * x ^ 20 +
      w ^ 9 * x ^ 40
  | 11 => w ^ 52 * x ^ 3 + w ^ 47 * x ^ 5 + w * x ^ 6 + w ^ 9 * x ^ 9 + w ^ 44 * x ^ 12 +
      w ^ 47 * x ^ 33 + w ^ 10 * x ^ 34 + w ^ 33 * x ^ 40
  | 12 => w * x ^ 6 + x ^ 9 + w * x ^ 10 + w ^ 4 * x ^ 17 + w * x ^ 24 + w * x ^ 33

/-- Vectorial Boolean representations $\mathbb{F}_2^6 \to \mathbb{F}_2^6$ of all 13 Banff 6-bit
quadratic APN functions via `Papers.arxiv_2103_00078.f64Basis`. -/
noncomputable def banffList (i : Fin 13) : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) :=
  fun x ↦ f64Basis.equivFun (banffPoly i (f64Basis.equivFun.symm x))

lemma banffList_def (i : Fin 13) (x : Fin 6 → ZMod 2) :
    banffList i x = f64Basis.equivFun (banffPoly i (f64Basis.equivFun.symm x)) := rfl

/-- Entry `4` of the Banff list is the Kim mapping. -/
theorem banffList_four_eq_kimMap : banffList 4 = kimMap := rfl

/-- Applies a 15-coefficient continuation to the quadratic homogeneous terms of Banff entry `i`. -/
def withBanffCoeffs {α β : Type*} (z o : α) (wp : ℕ → α)
    (f : α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → β)
    (i : Fin 13) : β :=
  match i with
  | 0 => f o z z z z z z z z z z z z z z
  | 1 => f o z (wp 11) (wp 1) z z z z z z z z z z z
  | 2 => f z (wp 1) z o z z (wp 4) (wp 1) (wp 4) (wp 1) z (wp 4) z (wp 1) z
  | 3 => f (wp 7) o z (wp 3) (wp 4) z o (wp 6) z z z z z z z
  | 4 => f o z z z o z z z z (wp 1) z z z z z
  | 5 => f o z z z z z (wp 17) (wp 17) (wp 17) (wp 17) z z z z z
  | 6 => f o (wp 11) z (wp 13) z z o z z z (wp 11) z z z o
  | 7 => f z (wp 25) z o z (wp 38) z (wp 25) z z z z (wp 25) z z
  | 8 => f z (wp 40) (wp 10) z z z z z (wp 62) z (wp 35) (wp 15) z z (wp 29)
  | 9 => f z z (wp 34) (wp 52) z (wp 48) z z (wp 6) z (wp 9) (wp 23) z (wp 25) z
  | 10 => f z z z o (wp 4) (wp 9) z (wp 4) (wp 9) z z z z (wp 9) z
  | 11 => f (wp 52) (wp 47) (wp 1) (wp 9) z (wp 44) z z z z (wp 47) (wp 10) z (wp 33) z
  | 12 => f z z (wp 1) o (wp 1) z (wp 4) z z (wp 1) (wp 1) z z z z

/-- Upper-triangular $6 \times 6$ coefficient matrix built from 15 entries `(q01, ..., q45)`. -/
def mat15 {α : Type*} (z q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 : α)
    (k l : Fin 6) : α :=
  match k, l with
  | 0, 1 => q01 | 0, 2 => q02 | 1, 2 => q12 | 0, 3 => q03 | 1, 3 => q13 | 2, 3 => q23
  | 0, 4 => q04 | 1, 4 => q14 | 2, 4 => q24 | 3, 4 => q34 | 0, 5 => q05 | 1, 5 => q15
  | 2, 5 => q25 | 3, 5 => q35 | 4, 5 => q45 | _, _ => z

/-- Quadratic homogeneous coefficient matrix over $\mathbb{F}_{2^6}$ for each of the 13 Banff
functions. -/
noncomputable def banffCoeff (i : Fin 13) : Fin 6 → Fin 6 → F64 :=
  withBanffCoeffs (0 : F64) 1 (fun e ↦ kimAlpha ^ e) (mat15 (0 : F64)) i

private lemma sum_filter_lt_fin6 {M : Type*} [AddCommMonoid M] (f : Fin 6 → Fin 6 → M) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2), f p.1 p.2) =
      f 0 1 + f 0 2 + f 1 2 + f 0 3 + f 1 3 + f 2 3 +
        f 0 4 + f 1 4 + f 2 4 + f 3 4 +
        f 0 5 + f 1 5 + f 2 5 + f 3 5 + f 4 5 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_six, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; abel

/-- Every Banff function is realized as `Papers.arxiv_2103_00078.quadHomogVecFun` over
`f64Basis`. -/
theorem banffList_eq_quadHomogVecFun (i : Fin 13) :
    banffList i = quadHomogVecFun f64Basis (banffCoeff i) := by
  funext x
  rw [banffList_def]
  have hqh : quadHomogVecFun f64Basis (banffCoeff i) x =
      f64Basis.equivFun
        (Polynomial.eval (f64Basis.equivFun.symm x) (quadHomogUnivariatePoly (banffCoeff i))) := by
    have h := congrArg f64Basis.equivFun (equivFun_symm_quadHomogVecFun f64Basis (banffCoeff i) x)
    simpa only [LinearEquiv.apply_symm_apply] using h
  rw [hqh]
  congr 1
  rw [eval_quadHomogUnivariatePoly]
  rw [sum_filter_lt_fin6 (fun k l : Fin 6 ↦
    banffCoeff i k l * (f64Basis.equivFun.symm x) ^ (2 ^ (k : ℕ) + 2 ^ (l : ℕ)))]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  have he3 : (2 : ℕ) ^ 0 + 2 ^ 1 = 3 := by decide
  have he5 : (2 : ℕ) ^ 0 + 2 ^ 2 = 5 := by decide
  have he6 : (2 : ℕ) ^ 1 + 2 ^ 2 = 6 := by decide
  have he9 : (2 : ℕ) ^ 0 + 2 ^ (3 : Fin 6).val = 9 := by decide
  have he10 : (2 : ℕ) ^ 1 + 2 ^ (3 : Fin 6).val = 10 := by decide
  have he12 : (2 : ℕ) ^ 2 + 2 ^ (3 : Fin 6).val = 12 := by decide
  have he17 : (2 : ℕ) ^ 0 + 2 ^ (4 : Fin 6).val = 17 := by decide
  have he18 : (2 : ℕ) ^ 1 + 2 ^ (4 : Fin 6).val = 18 := by decide
  have he20 : (2 : ℕ) ^ 2 + 2 ^ (4 : Fin 6).val = 20 := by decide
  have he24 : (2 : ℕ) ^ (3 : Fin 6).val + 2 ^ (4 : Fin 6).val = 24 := by decide
  have he33 : (2 : ℕ) ^ 0 + 2 ^ (5 : Fin 6).val = 33 := by decide
  have he34 : (2 : ℕ) ^ 1 + 2 ^ (5 : Fin 6).val = 34 := by decide
  have he36 : (2 : ℕ) ^ 2 + 2 ^ (5 : Fin 6).val = 36 := by decide
  have he40 : (2 : ℕ) ^ (3 : Fin 6).val + 2 ^ (5 : Fin 6).val = 40 := by decide
  have he48 : (2 : ℕ) ^ (4 : Fin 6).val + 2 ^ (5 : Fin 6).val = 48 := by decide
  rw [he3, he5, he6, he9, he10, he12, he17, he18, he20, he24, he33, he34, he36, he40, he48]
  fin_cases i <;>
    simp [banffPoly, banffCoeff, withBanffCoeffs, mat15]

/-- Every Banff 6-bit function has vectorial algebraic degree at most $2$. -/
theorem vecBoolDeg_banffList_le_two (i : Fin 13) : vecBoolDeg (banffList i) ≤ 2 := by
  rw [banffList_eq_quadHomogVecFun i]
  exact vecBoolDeg_quadHomogVecFun_le_two f64Basis (banffCoeff i)

end KimAndBanffDefs

section BanffAPNVerification

private structure B6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

private def B6.zero : B6 := ⟨false, false, false, false, false, false⟩
private def B6.one : B6 := ⟨true, false, false, false, false, false⟩
private def B6.isZero (x : B6) : Bool := !(x.b0 || x.b1 || x.b2 || x.b3 || x.b4 || x.b5)

private def B6.add (x y : B6) : B6 :=
  ⟨Bool.xor x.b0 y.b0, Bool.xor x.b1 y.b1, Bool.xor x.b2 y.b2,
   Bool.xor x.b3 y.b3, Bool.xor x.b4 y.b4, Bool.xor x.b5 y.b5⟩

private def B6.mulW (x : B6) : B6 :=
  ⟨x.b5, Bool.xor x.b0 x.b5, x.b1, Bool.xor x.b2 x.b5, Bool.xor x.b3 x.b5, x.b4⟩

private def B6.mul (x y : B6) : B6 :=
  cond x.isZero B6.zero <| cond y.isZero B6.zero <|
  let x1 := x.mulW; let x2 := x1.mulW; let x3 := x2.mulW
  let x4 := x3.mulW; let x5 := x4.mulW
  let r := cond y.b0 x B6.zero
  let r := cond y.b1 (r.add x1) r
  let r := cond y.b2 (r.add x2) r
  let r := cond y.b3 (r.add x3) r
  let r := cond y.b4 (r.add x4) r
  cond y.b5 (r.add x5) r

private def B6.sq (x : B6) : B6 :=
  ⟨Bool.xor (Bool.xor (Bool.xor x.b0 x.b3) x.b4) x.b5, Bool.xor x.b3 x.b4,
   Bool.xor x.b1 x.b4, x.b3,
   Bool.xor (Bool.xor (Bool.xor x.b2 x.b3) x.b4) x.b5, Bool.xor x.b4 x.b5⟩

private def B6.wPow : ℕ → B6
  | 0 => B6.one
  | n + 1 => (B6.wPow n).mulW

private def b6Bit (x : B6) : Fin 6 → Bool
  | 0 => x.b0 | 1 => x.b1 | 2 => x.b2 | 3 => x.b3 | 4 => x.b4 | 5 => x.b5

private def b6ToVec (x : B6) : Fin 6 → ZMod 2 := fun k ↦ cond (b6Bit x k) 1 0

private def vecToB6 (v : Fin 6 → ZMod 2) : B6 :=
  ⟨decide (v 0 = 1), decide (v 1 = 1), decide (v 2 = 1),
   decide (v 3 = 1), decide (v 4 = 1), decide (v 5 = 1)⟩

private lemma zmod2_cond_decide (a : ZMod 2) :
    cond (decide (a = 1)) (1 : ZMod 2) 0 = a := by
  rcases zmod2_cases a with h | h <;> simp [h]

private lemma b6ToVec_vecToB6 (v : Fin 6 → ZMod 2) : b6ToVec (vecToB6 v) = v := by
  ext k; fin_cases k <;> exact zmod2_cond_decide _

private noncomputable def b6ToF64 (x : B6) : F64 := f64Basis.equivFun.symm (b6ToVec x)

private lemma b6ToVec_zero : b6ToVec B6.zero = 0 := by ext k; fin_cases k <;> rfl

private lemma b6ToF64_zero : b6ToF64 B6.zero = 0 := by rw [b6ToF64, b6ToVec_zero, map_zero]

private lemma b6ToF64_one : b6ToF64 B6.one = 1 := by
  have h : b6ToVec B6.one = Pi.single 0 1 := by ext k; fin_cases k <;> rfl
  rw [b6ToF64, h, Module.Basis.equivFun_symm_apply]; simp [f64Basis_apply]

private lemma bool_xor_zmod2_vec (a b : Bool) :
    cond (Bool.xor a b) (1 : ZMod 2) 0 = cond a (1 : ZMod 2) 0 + cond b 1 0 := by
  cases a <;> cases b <;> rfl

private lemma b6ToVec_add (x y : B6) : b6ToVec (x.add y) = b6ToVec x + b6ToVec y := by
  ext k; fin_cases k <;> exact bool_xor_zmod2_vec _ _

private lemma b6ToF64_add (x y : B6) : b6ToF64 (x.add y) = b6ToF64 x + b6ToF64 y := by
  rw [b6ToF64, b6ToVec_add, map_add, b6ToF64, b6ToF64]

private lemma b6ToF64_expansion (x : B6) :
    b6ToF64 x = cond x.b0 (1 : F64) 0 + cond x.b1 kimAlpha 0 +
      cond x.b2 (kimAlpha ^ 2) 0 + cond x.b3 (kimAlpha ^ 3) 0 +
      cond x.b4 (kimAlpha ^ 4) 0 + cond x.b5 (kimAlpha ^ 5) 0 := by
  rw [b6ToF64, Module.Basis.equivFun_symm_apply, Fin.sum_univ_six]
  have hcond : ∀ (b : Bool) (u : F64), (cond b (1 : ZMod 2) 0) • u = cond b u 0 := fun b u ↦ by
    cases b <;> simp
  simp only [b6ToVec, b6Bit, f64Basis_apply, hcond, Fin.isValue, Fin.val_zero,
    pow_zero, Fin.val_one, pow_one, Fin.val_two]
  have h3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  rw [h3, h4, h5]

private lemma xor_bool_cond_f64 (a b : Bool) (u : F64) :
    cond (Bool.xor a b) u 0 = cond a u 0 + cond b u 0 := by
  cases a <;> cases b <;> simp [add_self_of_algebra_zmod2]

private lemma b6ToF64_mulW (x : B6) : b6ToF64 x.mulW = kimAlpha * b6ToF64 x := by
  rw [b6ToF64_expansion x.mulW, b6ToF64_expansion x]
  have h5 : kimAlpha * cond x.b5 (kimAlpha ^ 5) 0 =
      cond x.b5 (kimAlpha ^ 4) 0 + cond x.b5 (kimAlpha ^ 3) 0 +
        cond x.b5 kimAlpha 0 + cond x.b5 (1 : F64) 0 := by
    cases x.b5 <;> simp [← pow_succ', kimAlpha_pow_six]
  have h0 : kimAlpha * cond x.b0 (1 : F64) 0 = cond x.b0 kimAlpha 0 := by cases x.b0 <;> simp
  have h1 : kimAlpha * cond x.b1 kimAlpha 0 = cond x.b1 (kimAlpha ^ 2) 0 := by
    cases x.b1 <;> simp [sq]
  have h2 : kimAlpha * cond x.b2 (kimAlpha ^ 2) 0 = cond x.b2 (kimAlpha ^ 3) 0 := by
    cases x.b2 <;> simp [pow_succ']
  have h3 : kimAlpha * cond x.b3 (kimAlpha ^ 3) 0 = cond x.b3 (kimAlpha ^ 4) 0 := by
    cases x.b3 <;> simp [pow_succ']
  have h4 : kimAlpha * cond x.b4 (kimAlpha ^ 4) 0 = cond x.b4 (kimAlpha ^ 5) 0 := by
    cases x.b4 <;> simp [pow_succ']
  simp only [B6.mulW, xor_bool_cond_f64]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, h0, h1, h2, h3, h4, h5]
  ring

private lemma b6_eq_zero_of_isZero {x : B6} (hx : x.isZero = true) : x = B6.zero := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp [B6.isZero] at hx ⊢ ; rfl

private lemma b6ToF64_mul (x y : B6) : b6ToF64 (x.mul y) = b6ToF64 x * b6ToF64 y := by
  by_cases hx : x.isZero
  · rw [B6.mul, hx, Bool.cond_true, b6_eq_zero_of_isZero hx, b6ToF64_zero, zero_mul]
  · by_cases hy : y.isZero
    · rw [B6.mul, Bool.eq_false_iff.mpr hx, hy, Bool.cond_false, Bool.cond_true,
        b6_eq_zero_of_isZero hy, b6ToF64_zero, mul_zero]
    · rw [B6.mul, Bool.eq_false_iff.mpr hx, Bool.eq_false_iff.mpr hy, Bool.cond_false,
        Bool.cond_false]
      dsimp only
      have hap : ∀ (b : Bool) (r u : B6),
          b6ToF64 (cond b (r.add u) r) = b6ToF64 r + cond b (b6ToF64 u) 0 := fun b r u ↦ by
        cases b <;> simp [b6ToF64_add]
      have hap0 : ∀ (b : Bool) (u : B6),
          b6ToF64 (cond b u B6.zero) = cond b (b6ToF64 u) 0 := fun b u ↦ by
        cases b <;> simp [b6ToF64_zero]
      rw [hap, hap, hap, hap, hap, hap0]
      simp only [b6ToF64_mulW]
      conv_rhs => rw [b6ToF64_expansion y]
      have hm : ∀ (b : Bool) (u : F64),
          b6ToF64 x * cond b u 0 = cond b (b6ToF64 x * u) 0 := fun b u ↦ by
        cases b <;> simp
      have hc1 : ∀ (b : Bool) (u : F64),
          cond b (u * b6ToF64 x) 0 = cond b (b6ToF64 x * u) 0 := fun b u ↦ by
        rw [mul_comm u]
      rw [mul_add, mul_add, mul_add, mul_add, mul_add,
        hm y.b0 1, hm y.b1 kimAlpha, hm y.b2 (kimAlpha ^ 2), hm y.b3 (kimAlpha ^ 3),
        hm y.b4 (kimAlpha ^ 4), hm y.b5 (kimAlpha ^ 5), mul_one]
      have h2' : (kimAlpha * (kimAlpha * b6ToF64 x)) = b6ToF64 x * kimAlpha ^ 2 := by ring
      have h3' : (kimAlpha * (kimAlpha * (kimAlpha * b6ToF64 x))) =
          b6ToF64 x * kimAlpha ^ 3 := by ring
      have h4' : (kimAlpha * (kimAlpha * (kimAlpha * (kimAlpha * b6ToF64 x)))) =
          b6ToF64 x * kimAlpha ^ 4 := by ring
      have h5' : (kimAlpha * (kimAlpha * (kimAlpha * (kimAlpha * (kimAlpha * b6ToF64 x))))) =
          b6ToF64 x * kimAlpha ^ 5 := by ring
      rw [h5', h4', h3', h2', hc1 y.b1 kimAlpha]

private def allB6 (f : B6 → Bool) : Bool :=
  let s5 b0 b1 b2 b3 b4 := f ⟨b0, b1, b2, b3, b4, false⟩ && f ⟨b0, b1, b2, b3, b4, true⟩
  let s4 b0 b1 b2 b3 := s5 b0 b1 b2 b3 false && s5 b0 b1 b2 b3 true
  let s3 b0 b1 b2 := s4 b0 b1 b2 false && s4 b0 b1 b2 true
  let s2 b0 b1 := s3 b0 b1 false && s3 b0 b1 true
  let s1 b0 := s2 b0 false && s2 b0 true
  s1 false && s1 true

private lemma b6_sq_eq_mul_all : allB6 (fun x ↦ x.sq == x.mul x) = true := by rfl

private lemma b6ToF64_sq (x : B6) : b6ToF64 x.sq = b6ToF64 x ^ 2 := by
  have hall : ∀ y : B6, (y.sq == y.mul y) = true := fun y ↦ by
    have hf := b6_sq_eq_mul_all
    rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
      simp_all [allB6]
  rw [beq_iff_eq.mp (hall x), b6ToF64_mul, sq]

private lemma b6ToF64_wPow (n : ℕ) : b6ToF64 (B6.wPow n) = kimAlpha ^ n := by
  induction n with
  | zero => exact b6ToF64_one
  | succ n ih => rw [B6.wPow, b6ToF64_mulW, ih, pow_succ']

private structure Cols6 where
  c0 : B6
  c1 : B6
  c2 : B6
  c3 : B6
  c4 : B6
  c5 : B6

private def Cols6.zero : Cols6 := ⟨B6.zero, B6.zero, B6.zero, B6.zero, B6.zero, B6.zero⟩
private def Cols6.add (u v : Cols6) : Cols6 :=
  ⟨u.c0.add v.c0, u.c1.add v.c1, u.c2.add v.c2, u.c3.add v.c3, u.c4.add v.c4, u.c5.add v.c5⟩

private def Cols6.col (c : Cols6) : Fin 6 → B6
  | 0 => c.c0 | 1 => c.c1 | 2 => c.c2 | 3 => c.c3 | 4 => c.c4 | 5 => c.c5

private structure Piv6 where
  p0 : B6
  p1 : B6
  p2 : B6
  p3 : B6
  p4 : B6
  p5 : B6

private def Piv6.empty : Piv6 := ⟨B6.zero, B6.zero, B6.zero, B6.zero, B6.zero, B6.zero⟩

private def Piv6.insert (t : Piv6) (v : B6) : Piv6 :=
  let v := cond (v.b0 && t.p0.b0) (v.add t.p0) v
  cond v.b0 { t with p0 := v } <|
  let v := cond (v.b1 && t.p1.b1) (v.add t.p1) v
  cond v.b1 { t with p1 := v } <|
  let v := cond (v.b2 && t.p2.b2) (v.add t.p2) v
  cond v.b2 { t with p2 := v } <|
  let v := cond (v.b3 && t.p3.b3) (v.add t.p3) v
  cond v.b3 { t with p3 := v } <|
  let v := cond (v.b4 && t.p4.b4) (v.add t.p4) v
  cond v.b4 { t with p4 := v } <|
  let v := cond (v.b5 && t.p5.b5) (v.add t.p5) v
  cond v.b5 { t with p5 := v } t

private def Piv6.slot (t : Piv6) : Fin 6 → B6
  | 0 => t.p0 | 1 => t.p1 | 2 => t.p2 | 3 => t.p3 | 4 => t.p4 | 5 => t.p5

private def atLeastFive6 (a0 a1 a2 a3 a4 a5 : Bool) : Bool :=
  (!a0 && a1 && a2 && a3 && a4 && a5) || (a0 && !a1 && a2 && a3 && a4 && a5) ||
  (a0 && a1 && !a2 && a3 && a4 && a5) || (a0 && a1 && a2 && !a3 && a4 && a5) ||
  (a0 && a1 && a2 && a3 && !a4 && a5) || (a0 && a1 && a2 && a3 && a4 && !a5) ||
  (a0 && a1 && a2 && a3 && a4 && a5)

private def Cols6.rankGeFive (c : Cols6) : Bool :=
  let t := (((((Piv6.empty.insert c.c0).insert c.c1).insert c.c2).insert c.c3).insert c.c4).insert
    c.c5
  atLeastFive6 t.p0.b0 t.p1.b1 t.p2.b2 t.p3.b3 t.p4.b4 t.p5.b5

private def checkRowTree (nz : Bool) (acc : Cols6) : List Cols6 → Bool
  | [] => cond nz acc.rankGeFive true
  | r :: rs => checkRowTree nz acc rs && checkRowTree true (acc.add r) rs

private def quadPD15 (q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 : B6)
    (x a : B6) : B6 :=
  let x0 := x; let x1 := x0.sq; let x2 := x1.sq; let x3 := x2.sq; let x4 := x3.sq; let x5 := x4.sq
  let a0 := a; let a1 := a0.sq; let a2 := a1.sq; let a3 := a2.sq; let a4 := a3.sq; let a5 := a4.sq
  let t (c xi aj xj ai : B6) := cond c.isZero B6.zero (c.mul ((xi.mul aj).add (xj.mul ai)))
  (t q01 x0 a1 x1 a0).add ((t q02 x0 a2 x2 a0).add ((t q12 x1 a2 x2 a1).add
  ((t q03 x0 a3 x3 a0).add ((t q13 x1 a3 x3 a1).add ((t q23 x2 a3 x3 a2).add
  ((t q04 x0 a4 x4 a0).add ((t q14 x1 a4 x4 a1).add ((t q24 x2 a4 x4 a2).add
  ((t q34 x3 a4 x4 a3).add ((t q05 x0 a5 x5 a0).add ((t q15 x1 a5 x5 a1).add
  ((t q25 x2 a5 x5 a2).add ((t q35 x3 a5 x5 a3).add (t q45 x4 a5 x5 a4))))))))))))))

private def mkRowsFrom15 (q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 : B6) :
    Bool :=
  let pd := quadPD15 q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45
  let e0 : B6 := ⟨true, false, false, false, false, false⟩
  let e1 : B6 := ⟨false, true, false, false, false, false⟩
  let e2 : B6 := ⟨false, false, true, false, false, false⟩
  let e3 : B6 := ⟨false, false, false, true, false, false⟩
  let e4 : B6 := ⟨false, false, false, false, true, false⟩
  let e5 : B6 := ⟨false, false, false, false, false, true⟩
  let c01 := pd e0 e1; let c02 := pd e0 e2; let c12 := pd e1 e2
  let c03 := pd e0 e3; let c13 := pd e1 e3; let c23 := pd e2 e3
  let c04 := pd e0 e4; let c14 := pd e1 e4; let c24 := pd e2 e4; let c34 := pd e3 e4
  let c05 := pd e0 e5; let c15 := pd e1 e5; let c25 := pd e2 e5
  let c35 := pd e3 e5; let c45 := pd e4 e5
  let z := B6.zero
  checkRowTree false Cols6.zero
    [⟨z, c01, c02, c03, c04, c05⟩, ⟨c01, z, c12, c13, c14, c15⟩,
     ⟨c02, c12, z, c23, c24, c25⟩, ⟨c03, c13, c23, z, c34, c35⟩,
     ⟨c04, c14, c24, c34, z, c45⟩, ⟨c05, c15, c25, c35, c45, z⟩]

private lemma banff_check_all13 :
    (List.finRange 13).all (withBanffCoeffs B6.zero B6.one B6.wPow mkRowsFrom15) = true := by
  rfl

private def Piv6.Inv (S : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (t : Piv6) : Prop :=
  (∀ k : Fin 6, b6ToVec (t.slot k) ∈ S) ∧
    (∀ j k : Fin 6, j < k → b6Bit (t.slot k) j = false)

private lemma piv6_inv_empty (S : Submodule (ZMod 2) (Fin 6 → ZMod 2)) : Piv6.Inv S Piv6.empty :=
  ⟨fun k ↦ by fin_cases k <;> simp [Piv6.empty, Piv6.slot, b6ToVec_zero],
   fun j k _ ↦ by fin_cases k <;> fin_cases j <;> rfl⟩

private lemma pivStep_mem {S : Submodule (ZMod 2) (Fin 6 → ZMod 2)} {v p : B6}
    (hv : b6ToVec v ∈ S) (hp : b6ToVec p ∈ S) (b : Bool) :
    b6ToVec (cond b (v.add p) v) ∈ S := by
  cases b <;> [exact hv; rw [Bool.cond_true, b6ToVec_add]]
  exact S.add_mem hv hp

private lemma pivStep_bit_false {v p : B6} (j : Fin 6)
    (hv : b6Bit v j = false) (hp : b6Bit p j = false) (b : Bool) :
    b6Bit (cond b (v.add p) v) j = false := by
  have hb : b6Bit (v.add p) j = Bool.xor (b6Bit v j) (b6Bit p j) := by fin_cases j <;> rfl
  cases b <;> [exact hv; rw [Bool.cond_true, hb, hv, hp]]; rfl

private lemma piv6_inv_update (S : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (t t' : Piv6) (k₀ : Fin 6) (vk : B6)
    (hmem : ∀ k : Fin 6, b6ToVec (t.slot k) ∈ S)
    (hech : ∀ j k : Fin 6, j < k → b6Bit (t.slot k) j = false)
    (hslot_eq : t'.slot k₀ = vk) (hslot_ne : ∀ k ≠ k₀, t'.slot k = t.slot k)
    (hvk_mem : b6ToVec vk ∈ S) (hvk_ech : ∀ j < k₀, b6Bit vk j = false) :
    Piv6.Inv S t' := by
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · by_cases hk : k = k₀
    · subst hk; rwa [hslot_eq]
    · rw [hslot_ne k hk]; exact hmem k
  · by_cases hk : k = k₀
    · subst hk; rw [hslot_eq]; exact hvk_ech j hjk
    · rw [hslot_ne k hk]; exact hech j k hjk

private lemma piv6_inv_insert {S : Submodule (ZMod 2) (Fin 6 → ZMod 2)} {t : Piv6} {v : B6}
    (ht : Piv6.Inv S t) (hv : b6ToVec v ∈ S) : Piv6.Inv S (t.insert v) := by
  rcases ht with ⟨hmem, hech⟩
  rw [Piv6.insert]; dsimp only
  let v0 := cond (v.b0 && t.p0.b0) (v.add t.p0) v
  have hv0 : b6ToVec v0 ∈ S := pivStep_mem hv (hmem 0) _
  by_cases hb0 : v0.b0 = true
  · rw [hb0, Bool.cond_true]
    exact piv6_inv_update S t { t with p0 := v0 } 0 v0 hmem hech rfl
      (fun k hk ↦ by fin_cases k <;> (try rfl); exact absurd rfl hk) hv0
      (fun j hj ↦ by exfalso; exact Fin.not_lt_zero j hj)
  · have hb0F : v0.b0 = false := Bool.eq_false_iff.mpr hb0; rw [hb0F, Bool.cond_false]
    let v1 := cond (v0.b1 && t.p1.b1) (v0.add t.p1) v0
    have hv1 : b6ToVec v1 ∈ S := pivStep_mem hv0 (hmem 1) _
    have hv1_0 : b6Bit v1 0 = false := pivStep_bit_false 0 hb0F (hech 0 1 (by decide)) _
    by_cases hb1 : v1.b1 = true
    · rw [hb1, Bool.cond_true]
      exact piv6_inv_update S t { t with p1 := v1 } 1 v1 hmem hech rfl
        (fun k hk ↦ by fin_cases k <;> (try rfl); exact absurd rfl hk) hv1
        (fun j hj ↦ by
          fin_cases j <;> (try exact hv1_0) <;>
            (exfalso; simp only [Fin.lt_def] at hj; omega))
    · have hb1F : v1.b1 = false := Bool.eq_false_iff.mpr hb1; rw [hb1F, Bool.cond_false]
      let v2 := cond (v1.b2 && t.p2.b2) (v1.add t.p2) v1
      have hv2 : b6ToVec v2 ∈ S := pivStep_mem hv1 (hmem 2) _
      have hv2_0 : b6Bit v2 0 = false := pivStep_bit_false 0 hv1_0 (hech 0 2 (by decide)) _
      have hv2_1 : b6Bit v2 1 = false := pivStep_bit_false 1 hb1F (hech 1 2 (by decide)) _
      by_cases hb2 : v2.b2 = true
      · rw [hb2, Bool.cond_true]
        exact piv6_inv_update S t { t with p2 := v2 } 2 v2 hmem hech rfl
          (fun k hk ↦ by fin_cases k <;> (try rfl); exact absurd rfl hk) hv2
          (fun j hj ↦ by
            fin_cases j <;> (try exact hv2_0) <;> (try exact hv2_1) <;>
              (exfalso; simp only [Fin.lt_def] at hj; omega))
      · have hb2F : v2.b2 = false := Bool.eq_false_iff.mpr hb2; rw [hb2F, Bool.cond_false]
        let v3 := cond (v2.b3 && t.p3.b3) (v2.add t.p3) v2
        have hv3 : b6ToVec v3 ∈ S := pivStep_mem hv2 (hmem 3) _
        have hv3_0 : b6Bit v3 0 = false := pivStep_bit_false 0 hv2_0 (hech 0 3 (by decide)) _
        have hv3_1 : b6Bit v3 1 = false := pivStep_bit_false 1 hv2_1 (hech 1 3 (by decide)) _
        have hv3_2 : b6Bit v3 2 = false := pivStep_bit_false 2 hb2F (hech 2 3 (by decide)) _
        by_cases hb3 : v3.b3 = true
        · rw [hb3, Bool.cond_true]
          exact piv6_inv_update S t { t with p3 := v3 } 3 v3 hmem hech rfl
            (fun k hk ↦ by fin_cases k <;> (try rfl); exact absurd rfl hk) hv3
            (fun j hj ↦ by
              fin_cases j <;> (try exact hv3_0) <;> (try exact hv3_1) <;>
                (try exact hv3_2) <;> (exfalso; simp only [Fin.lt_def] at hj; omega))
        · have hb3F : v3.b3 = false := Bool.eq_false_iff.mpr hb3; rw [hb3F, Bool.cond_false]
          let v4 := cond (v3.b4 && t.p4.b4) (v3.add t.p4) v3
          have hv4 : b6ToVec v4 ∈ S := pivStep_mem hv3 (hmem 4) _
          have hv4_0 : b6Bit v4 0 = false := pivStep_bit_false 0 hv3_0 (hech 0 4 (by decide)) _
          have hv4_1 : b6Bit v4 1 = false := pivStep_bit_false 1 hv3_1 (hech 1 4 (by decide)) _
          have hv4_2 : b6Bit v4 2 = false := pivStep_bit_false 2 hv3_2 (hech 2 4 (by decide)) _
          have hv4_3 : b6Bit v4 3 = false := pivStep_bit_false 3 hb3F (hech 3 4 (by decide)) _
          by_cases hb4 : v4.b4 = true
          · rw [hb4, Bool.cond_true]
            exact piv6_inv_update S t { t with p4 := v4 } 4 v4 hmem hech rfl
              (fun k hk ↦ by fin_cases k <;> (try rfl); exact absurd rfl hk) hv4
              (fun j hj ↦ by
                fin_cases j <;> (try exact hv4_0) <;> (try exact hv4_1) <;>
                  (try exact hv4_2) <;> (try exact hv4_3) <;>
                  (exfalso; simp only [Fin.lt_def] at hj; omega))
          · have hb4F : v4.b4 = false := Bool.eq_false_iff.mpr hb4; rw [hb4F, Bool.cond_false]
            let v5 := cond (v4.b5 && t.p5.b5) (v4.add t.p5) v4
            have hv5 : b6ToVec v5 ∈ S := pivStep_mem hv4 (hmem 5) _
            have hv5_0 : b6Bit v5 0 = false := pivStep_bit_false 0 hv4_0 (hech 0 5 (by decide)) _
            have hv5_1 : b6Bit v5 1 = false := pivStep_bit_false 1 hv4_1 (hech 1 5 (by decide)) _
            have hv5_2 : b6Bit v5 2 = false := pivStep_bit_false 2 hv4_2 (hech 2 5 (by decide)) _
            have hv5_3 : b6Bit v5 3 = false := pivStep_bit_false 3 hv4_3 (hech 3 5 (by decide)) _
            have hv5_4 : b6Bit v5 4 = false := pivStep_bit_false 4 hb4F (hech 4 5 (by decide)) _
            by_cases hb5 : v5.b5 = true
            · rw [hb5, Bool.cond_true]
              exact piv6_inv_update S t { t with p5 := v5 } 5 v5 hmem hech rfl
                (fun k hk ↦ by fin_cases k <;> (try rfl); exact absurd rfl hk) hv5
                (fun j hj ↦ by
                  fin_cases j <;> (try exact hv5_0) <;> (try exact hv5_1) <;>
                    (try exact hv5_2) <;> (try exact hv5_3) <;> (try exact hv5_4);
                    (exfalso; simp only [Fin.lt_def] at hj; omega))
            · rw [Bool.eq_false_iff.mpr hb5, Bool.cond_false]; exact ⟨hmem, hech⟩

private lemma atLeastFive6_card {a0 a1 a2 a3 a4 a5 : Bool}
    (h : atLeastFive6 a0 a1 a2 a3 a4 a5 = true) :
    5 ≤ #{k : Fin 6 | (![a0, a1, a2, a3, a4, a5] k) = true} := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
    revert h <;> decide

private lemma finrank_ge_five_of_rankGeFive {L : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)}
    {c : Cols6} (hc : ∀ j : Fin 6, L (Pi.single j 1) = b6ToVec (c.col j))
    (hrk : c.rankGeFive = true) :
    5 ≤ Module.finrank (ZMod 2) (LinearMap.range L) := by
  have hc_mem : ∀ j : Fin 6, b6ToVec (c.col j) ∈ LinearMap.range L := fun j ↦ ⟨Pi.single j 1, hc j⟩
  have hinv := piv6_inv_insert (piv6_inv_insert (piv6_inv_insert (piv6_inv_insert
    (piv6_inv_insert (piv6_inv_insert (piv6_inv_empty (LinearMap.range L))
      (hc_mem 0)) (hc_mem 1)) (hc_mem 2)) (hc_mem 3)) (hc_mem 4)) (hc_mem 5)
  let t : Piv6 :=
    ((((((Piv6.empty.insert (c.col 0)).insert (c.col 1)).insert (c.col 2)).insert
      (c.col 3)).insert (c.col 4)).insert (c.col 5))
  let A : Finset (Fin 6) := Finset.univ.filter fun k : Fin 6 ↦ b6Bit (t.slot k) k = true
  have hcardA : 5 ≤ A.card := by
    have heqA : A = Finset.univ.filter fun k : Fin 6 ↦
        ![t.p0.b0, t.p1.b1, t.p2.b2, t.p3.b3, t.p4.b4, t.p5.b5] k = true := by
      ext k; fin_cases k <;> rfl
    exact heqA ▸ atLeastFive6_card hrk
  let u : A → LinearMap.range L := fun k ↦ ⟨b6ToVec (t.slot k.1), hinv.1 k.1⟩
  have hli : LinearIndependent (ZMod 2) u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k; by_contra hgk
    let S' : Finset (Fin 6) := (Finset.univ.filter fun m : A ↦ g m ≠ 0).image Subtype.val
    have hS'ne : S'.Nonempty :=
      ⟨k.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk⟩)⟩
    rcases Finset.mem_image.mp (Finset.min'_mem S' hS'ne) with ⟨m₀, hm₀, hm₀_min⟩
    have hsum0 : (∑ m : A, g m • b6ToVec (t.slot m.1)) m₀.1 = 0 := by
      have hg' := congrArg (fun z : LinearMap.range L ↦ (z : Fin 6 → ZMod 2) m₀.1) hg
      simpa [u, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hg'
    have hterm : ∀ m : A, (g m • b6ToVec (t.slot m.1)) m₀.1 = if m = m₀ then 1 else 0 := fun m ↦ by
      by_cases hmm : m = m₀
      · subst hmm
        have hgm : g m = 1 := (zmod2_cases (g m)).resolve_left (Finset.mem_filter.mp hm₀).2
        simp [hgm, b6ToVec, (Finset.mem_filter.mp m.2).2]
      · by_cases hgm0 : g m = 0
        · simp [hgm0, hmm]
        · have hle : m₀.1 ≤ m.1 := hm₀_min.symm ▸ Finset.min'_le S' m.1
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgm0⟩))
          have hlt : m₀.1 < m.1 := lt_of_le_of_ne hle fun heq ↦ hmm (Subtype.ext heq.symm)
          simp only [hmm, ↓reduceIte]
          rw [Pi.smul_apply, smul_eq_mul, b6ToVec, hinv.2 m₀.1 m.1 hlt]
          simp
    simp only [Finset.sum_apply] at hsum0
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq'] at hsum0
    simp at hsum0
  have hcard_le := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard_le
  exact hcardA.trans hcard_le

private lemma checkRowTree_spec {rs : List Cols6} {nz : Bool} {acc : Cols6}
    (h : checkRowTree nz acc rs = true) :
    ∀ bs : List Bool, bs.length = rs.length → (nz = true ∨ ∃ b ∈ bs, b = true) →
      (List.foldl (fun a (p : Bool × Cols6) ↦ cond p.1 (a.add p.2) a) acc
        (bs.zip rs)).rankGeFive = true := by
  induction rs generalizing nz acc with
  | nil =>
    intro bs hlen hnz
    cases bs with
    | nil =>
      rcases hnz with rfl | ⟨b, hb, _⟩
      · simpa [checkRowTree] using h
      · simp at hb
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro bs hlen hnz
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [checkRowTree, Bool.and_eq_true] at h
      have hlen' : bs'.length = rs.length := by simpa using hlen
      cases b
      · have hnz' : nz = true ∨ ∃ b' ∈ bs', b' = true := by
          rcases hnz with h1 | ⟨b', hb', hb't⟩
          · exact Or.inl h1
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · contradiction
            · exact Or.inr ⟨b', hb'', hb't⟩
        simpa using ih h.1 bs' hlen' hnz'
      · simpa using ih h.2 bs' hlen' (Or.inl rfl)

private lemma b6ToF64_sq_pow {x : B6} {k : ℕ} {y : B6} (hy : b6ToF64 y = (b6ToF64 x) ^ (2 ^ k)) :
    b6ToF64 y.sq = (b6ToF64 x) ^ (2 ^ (k + 1)) := by
  rw [b6ToF64_sq, hy, ← pow_mul, ← pow_succ]

private lemma b6ToF64_quadPD15 {q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 : B6}
    (x a : B6) :
    b6ToF64 (quadPD15 q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 x a) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
        b6ToF64 (mat15 B6.zero q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45
          p.1 p.2) *
          ((b6ToF64 x) ^ (2 ^ (p.1 : ℕ)) * (b6ToF64 a) ^ (2 ^ (p.2 : ℕ)) +
            (b6ToF64 x) ^ (2 ^ (p.2 : ℕ)) * (b6ToF64 a) ^ (2 ^ (p.1 : ℕ))) := by
  let q := mat15 B6.zero q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45
  let f : Fin 6 → Fin 6 → F64 := fun k l ↦
    b6ToF64 (q k l) * ((b6ToF64 x) ^ (2 ^ (k : ℕ)) * (b6ToF64 a) ^ (2 ^ (l : ℕ)) +
      (b6ToF64 x) ^ (2 ^ (l : ℕ)) * (b6ToF64 a) ^ (2 ^ (k : ℕ)))
  rw [sum_filter_lt_fin6 f]
  have hterm : ∀ (c xi aj xj ai : B6) (k l : Fin 6), c = q k l →
      b6ToF64 xi = (b6ToF64 x) ^ (2 ^ (k : ℕ)) → b6ToF64 aj = (b6ToF64 a) ^ (2 ^ (l : ℕ)) →
      b6ToF64 xj = (b6ToF64 x) ^ (2 ^ (l : ℕ)) → b6ToF64 ai = (b6ToF64 a) ^ (2 ^ (k : ℕ)) →
      b6ToF64 (cond c.isZero B6.zero (c.mul ((xi.mul aj).add (xj.mul ai)))) = f k l := by
    intro c xi aj xj ai k l hc hxi haj hxj hai; subst hc
    cases hz : (q k l).isZero
    · rw [Bool.cond_false, b6ToF64_mul, b6ToF64_add, b6ToF64_mul, b6ToF64_mul, hxi, haj, hxj, hai]
    · rw [Bool.cond_true, b6ToF64_zero]
      dsimp only [f]
      rw [b6_eq_zero_of_isZero hz, b6ToF64_zero, zero_mul]
  have hx0 : b6ToF64 x = (b6ToF64 x) ^ (2 ^ 0) := by simp
  have hx1 := b6ToF64_sq_pow hx0; have hx2 := b6ToF64_sq_pow hx1
  have hx3 := b6ToF64_sq_pow hx2; have hx4 := b6ToF64_sq_pow hx3; have hx5 := b6ToF64_sq_pow hx4
  have ha0 : b6ToF64 a = (b6ToF64 a) ^ (2 ^ 0) := by simp
  have ha1 := b6ToF64_sq_pow ha0; have ha2 := b6ToF64_sq_pow ha1
  have ha3 := b6ToF64_sq_pow ha2; have ha4 := b6ToF64_sq_pow ha3; have ha5 := b6ToF64_sq_pow ha4
  rw [quadPD15]; dsimp only; simp only [b6ToF64_add]
  rw [hterm q01 _ _ _ _ 0 1 rfl hx0 ha1 hx1 ha0, hterm q02 _ _ _ _ 0 2 rfl hx0 ha2 hx2 ha0,
    hterm q12 _ _ _ _ 1 2 rfl hx1 ha2 hx2 ha1, hterm q03 _ _ _ _ 0 3 rfl hx0 ha3 hx3 ha0,
    hterm q13 _ _ _ _ 1 3 rfl hx1 ha3 hx3 ha1, hterm q23 _ _ _ _ 2 3 rfl hx2 ha3 hx3 ha2,
    hterm q04 _ _ _ _ 0 4 rfl hx0 ha4 hx4 ha0, hterm q14 _ _ _ _ 1 4 rfl hx1 ha4 hx4 ha1,
    hterm q24 _ _ _ _ 2 4 rfl hx2 ha4 hx4 ha2, hterm q34 _ _ _ _ 3 4 rfl hx3 ha4 hx4 ha3,
    hterm q05 _ _ _ _ 0 5 rfl hx0 ha5 hx5 ha0, hterm q15 _ _ _ _ 1 5 rfl hx1 ha5 hx5 ha1,
    hterm q25 _ _ _ _ 2 5 rfl hx2 ha5 hx5 ha2, hterm q35 _ _ _ _ 3 5 rfl hx3 ha5 hx5 ha3,
    hterm q45 _ _ _ _ 4 5 rfl hx4 ha5 hx5 ha4]
  ring

private lemma polarizedDeriv_quadHomogVecFun_f64 (q : Fin 6 → Fin 6 → F64)
    (x a : Fin 6 → ZMod 2) :
    f64Basis.equivFun.symm (polarizedDeriv (quadHomogVecFun f64Basis q) x a) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2),
        q p.1 p.2 * ((f64Basis.equivFun.symm x) ^ (2 ^ (p.1 : ℕ)) *
            (f64Basis.equivFun.symm a) ^ (2 ^ (p.2 : ℕ)) +
          (f64Basis.equivFun.symm x) ^ (2 ^ (p.2 : ℕ)) *
            (f64Basis.equivFun.symm a) ^ (2 ^ (p.1 : ℕ))) := by
  let P := quadHomogUnivariatePoly q
  let U := f64Basis.equivFun.symm x; let V := f64Basis.equivFun.symm a
  have hpd : f64Basis.equivFun.symm (polarizedDeriv (quadHomogVecFun f64Basis q) x a) =
      Polynomial.eval (U + V) P + Polynomial.eval U P + Polynomial.eval V P := by
    simp only [polarizedDeriv_apply, quadHomogVecFun_zero, add_zero, map_add,
      equivFun_symm_quadHomogVecFun, U, V, P]
  rw [hpd]; simp only [P, eval_quadHomogUnivariatePoly]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hterm : ∀ k l : ℕ, (U + V) ^ (2 ^ k + 2 ^ l) + U ^ (2 ^ k + 2 ^ l) + V ^ (2 ^ k + 2 ^ l) =
      U ^ (2 ^ k) * V ^ (2 ^ l) + U ^ (2 ^ l) * V ^ (2 ^ k) := fun k l ↦ by
    have hu : (U + V) ^ (2 ^ k) = U ^ (2 ^ k) + V ^ (2 ^ k) := by
      rw [← frobPowRingHom_apply k (U + V), map_add, frobPowRingHom_apply, frobPowRingHom_apply]
    have hv : (U + V) ^ (2 ^ l) = U ^ (2 ^ l) + V ^ (2 ^ l) := by
      rw [← frobPowRingHom_apply l (U + V), map_add, frobPowRingHom_apply, frobPowRingHom_apply]
    rw [pow_add, hu, hv, pow_add U, pow_add V]
    calc (U ^ 2 ^ k + V ^ 2 ^ k) * (U ^ 2 ^ l + V ^ 2 ^ l) +
          U ^ 2 ^ k * U ^ 2 ^ l + V ^ 2 ^ k * V ^ 2 ^ l
        = (U ^ 2 ^ k * U ^ 2 ^ l + U ^ 2 ^ k * U ^ 2 ^ l) +
            (V ^ 2 ^ k * V ^ 2 ^ l + V ^ 2 ^ k * V ^ 2 ^ l) +
            (U ^ 2 ^ k * V ^ 2 ^ l + U ^ 2 ^ l * V ^ 2 ^ k) := by ring
      _ = U ^ 2 ^ k * V ^ 2 ^ l + U ^ 2 ^ l * V ^ 2 ^ k := by
          rw [add_self_of_algebra_zmod2, add_self_of_algebra_zmod2, zero_add, zero_add]
  rw [← mul_add, ← mul_add, hterm (p.1 : ℕ) (p.2 : ℕ)]

private lemma b6ToF64_mat15
    (q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 : B6) (k l : Fin 6) :
    b6ToF64 (mat15 B6.zero q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 k l) =
      mat15 (0 : F64) (b6ToF64 q01) (b6ToF64 q02) (b6ToF64 q12) (b6ToF64 q03) (b6ToF64 q13)
        (b6ToF64 q23) (b6ToF64 q04) (b6ToF64 q14) (b6ToF64 q24) (b6ToF64 q34) (b6ToF64 q05)
        (b6ToF64 q15) (b6ToF64 q25) (b6ToF64 q35) (b6ToF64 q45) k l := by
  fin_cases k <;> fin_cases l <;> simp [mat15, b6ToF64_zero]

private lemma b6_basis_eq_single (j : Fin 6) :
    b6ToVec ((![⟨true, false, false, false, false, false⟩,
      ⟨false, true, false, false, false, false⟩,
      ⟨false, false, true, false, false, false⟩,
      ⟨false, false, false, true, false, false⟩,
      ⟨false, false, false, false, true, false⟩,
      ⟨false, false, false, false, false, true⟩] : Fin 6 → B6) j) = Pi.single j 1 := by
  ext k; fin_cases j <;> fin_cases k <;> rfl

private lemma foldl_cond_add_col (bs : List Bool) (rs : List Cols6) (acc : Cols6) (j : Fin 6) :
    b6ToVec ((List.foldl (fun a (p : Bool × Cols6) ↦ cond p.1 (a.add p.2) a)
      acc (bs.zip rs)).col j) =
      b6ToVec (acc.col j) +
        ((bs.zip rs).map fun p ↦ if p.1 then b6ToVec (p.2.col j) else 0).sum := by
  induction bs generalizing rs acc with
  | nil => simp
  | cons b bs ih =>
    cases rs with
    | nil => simp
    | cons r rs =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons, ih]
      cases b
      · simp
      · have hcol : (acc.add r).col j = (acc.col j).add (r.col j) := by fin_cases j <;> rfl
        rw [Bool.cond_true, hcol, b6ToVec_add, add_assoc]; simp

private lemma b6ToVec_eq_sum (x : B6) :
    b6ToVec x =
      (if x.b0 then Pi.single 0 1 else 0) + (if x.b1 then Pi.single 1 1 else 0) +
      (if x.b2 then Pi.single 2 1 else 0) + (if x.b3 then Pi.single 3 1 else 0) +
      (if x.b4 then Pi.single 4 1 else 0) + (if x.b5 then Pi.single 5 1 else 0) := by
  have hite : ∀ (b : Bool) (f : Fin 6 → ZMod 2) (k : Fin 6),
      (if b then f else 0) k = if b then f k else 0 := fun b f k ↦ by cases b <;> rfl
  ext k
  simp only [Pi.add_apply, hite]
  fin_cases k <;> simp [b6ToVec, b6Bit]

private lemma apn_of_mkRowsFrom15 {F : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2)}
    (q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 : B6)
    (hF : F = quadHomogVecFun f64Basis
      (mat15 (0 : F64) (b6ToF64 q01) (b6ToF64 q02) (b6ToF64 q12) (b6ToF64 q03) (b6ToF64 q13)
        (b6ToF64 q23) (b6ToF64 q04) (b6ToF64 q14) (b6ToF64 q24) (b6ToF64 q34) (b6ToF64 q05)
        (b6ToF64 q15) (b6ToF64 q25) (b6ToF64 q35) (b6ToF64 q45)))
    (hcheck : mkRowsFrom15 q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45 = true) :
    IsAlmostPerfectNonlinear F := by
  have hdeg : vecBoolDeg F ≤ 2 := by rw [hF]; exact vecBoolDeg_quadHomogVecFun_le_two _ _
  rw [isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two (by decide) hdeg]
  let pd := quadPD15 q01 q02 q12 q03 q13 q23 q04 q14 q24 q34 q05 q15 q25 q35 q45
  let e : Fin 6 → B6 := ![⟨true, false, false, false, false, false⟩,
    ⟨false, true, false, false, false, false⟩, ⟨false, false, true, false, false, false⟩,
    ⟨false, false, false, true, false, false⟩, ⟨false, false, false, false, true, false⟩,
    ⟨false, false, false, false, false, true⟩]
  have hpd_bridge : ∀ x a : B6,
      b6ToVec (pd x a) = polarizedDeriv F (b6ToVec x) (b6ToVec a) := by
    intro x a; apply f64Basis.equivFun.symm.injective
    change b6ToF64 (pd x a) = f64Basis.equivFun.symm (polarizedDeriv F (b6ToVec x) (b6ToVec a))
    rw [b6ToF64_quadPD15, hF, polarizedDeriv_quadHomogVecFun_f64]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [b6ToF64_mat15]; rfl
  let c01 := pd (e 0) (e 1); let c02 := pd (e 0) (e 2); let c12 := pd (e 1) (e 2)
  let c03 := pd (e 0) (e 3); let c13 := pd (e 1) (e 3); let c23 := pd (e 2) (e 3)
  let c04 := pd (e 0) (e 4); let c14 := pd (e 1) (e 4); let c24 := pd (e 2) (e 4)
  let c34 := pd (e 3) (e 4); let c05 := pd (e 0) (e 5); let c15 := pd (e 1) (e 5)
  let c25 := pd (e 2) (e 5); let c35 := pd (e 3) (e 5); let c45 := pd (e 4) (e 5)
  let r0 : Cols6 := ⟨B6.zero, c01, c02, c03, c04, c05⟩
  let r1 : Cols6 := ⟨c01, B6.zero, c12, c13, c14, c15⟩
  let r2 : Cols6 := ⟨c02, c12, B6.zero, c23, c24, c25⟩
  let r3 : Cols6 := ⟨c03, c13, c23, B6.zero, c34, c35⟩
  let r4 : Cols6 := ⟨c04, c14, c24, c34, B6.zero, c45⟩
  let r5 : Cols6 := ⟨c05, c15, c25, c35, c45, B6.zero⟩
  let rk : Fin 6 → Cols6 := ![r0, r1, r2, r3, r4, r5]
  let rs : List Cols6 := [r0, r1, r2, r3, r4, r5]
  intro a ha
  let L := polarizedDerivLinear hdeg a; let aB := vecToB6 a
  have haB_ne : aB ≠ B6.zero := fun h ↦ ha (by
    have hz := congrArg b6ToVec h; rwa [b6ToVec_vecToB6, b6ToVec_zero] at hz)
  let bs : List Bool := [aB.b0, aB.b1, aB.b2, aB.b3, aB.b4, aB.b5]
  have hnz : ∃ b ∈ bs, b = true := by
    by_contra hall; push Not at hall; apply haB_ne
    rcases haB : aB with ⟨b0, b1, b2, b3, b4, b5⟩
    have hb0 : b0 = false := Bool.eq_false_iff.mpr (hall b0 (by simp [bs, haB]))
    have hb1 : b1 = false := Bool.eq_false_iff.mpr (hall b1 (by simp [bs, haB]))
    have hb2 : b2 = false := Bool.eq_false_iff.mpr (hall b2 (by simp [bs, haB]))
    have hb3 : b3 = false := Bool.eq_false_iff.mpr (hall b3 (by simp [bs, haB]))
    have hb4 : b4 = false := Bool.eq_false_iff.mpr (hall b4 (by simp [bs, haB]))
    have hb5 : b5 = false := Bool.eq_false_iff.mpr (hall b5 (by simp [bs, haB]))
    subst hb0 hb1 hb2 hb3 hb4 hb5; rfl
  have hcols_rank := checkRowTree_spec hcheck bs rfl (Or.inr hnz)
  let cols : Cols6 :=
    List.foldl (fun acc (p : Bool × Cols6) ↦ cond p.1 (acc.add p.2) acc) Cols6.zero (bs.zip rs)
  have hcol_eq : ∀ j : Fin 6, L (Pi.single j 1) = b6ToVec (cols.col j) := by
    intro j; rw [polarizedDerivLinear_apply]
    have hzero_col : b6ToVec (Cols6.zero.col j) = 0 := by
      have hz : Cols6.zero.col j = B6.zero := by fin_cases j <;> rfl
      rw [hz, b6ToVec_zero]
    have hfold := foldl_cond_add_col bs rs Cols6.zero j
    change b6ToVec (cols.col j) = _ at hfold
    rw [hzero_col, zero_add] at hfold
    have ha_decomp : a =
        (if aB.b0 then b6ToVec (e 0) else 0) + (if aB.b1 then b6ToVec (e 1) else 0) +
        (if aB.b2 then b6ToVec (e 2) else 0) + (if aB.b3 then b6ToVec (e 3) else 0) +
        (if aB.b4 then b6ToVec (e 4) else 0) + (if aB.b5 then b6ToVec (e 5) else 0) := by
      rw [← b6ToVec_vecToB6 a, b6ToVec_eq_sum aB]
      dsimp only [e]
      simp only [← b6_basis_eq_single]
    have hrs_col : ∀ r : Fin 6,
        b6ToVec ((rk r).col j) = polarizedDeriv F (Pi.single j 1) (b6ToVec (e r)) := by
      intro r; rw [← b6_basis_eq_single j]
      fin_cases j <;> fin_cases r <;>
        first
        | exact b6ToVec_zero.trans (polarizedDeriv_self F _).symm
        | exact hpd_bridge _ _
        | exact (hpd_bridge _ _).trans (polarizedDeriv_comm F _ _)
    have hpd_ite : ∀ (b : Bool) (r : Fin 6),
        polarizedDeriv F (Pi.single j 1) (if b then b6ToVec (e r) else 0) =
          if b then b6ToVec ((rk r).col j) else 0 := fun b r ↦ by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, polarizedDeriv_zero_right, hrs_col r]
    rw [ha_decomp]
    simp only [polarizedDeriv_add_right_of_vecBoolDeg_le_two hdeg,
      hpd_ite aB.b0 0, hpd_ite aB.b1 1, hpd_ite aB.b2 2,
      hpd_ite aB.b3 3, hpd_ite aB.b4 4, hpd_ite aB.b5 5]
    rw [hfold]
    simp [bs, rs, rk, add_assoc]
  classical
  have h5 := finrank_ge_five_of_rankGeFive hcol_eq hcols_rank
  have hrk := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker L) ≤ 1 := by omega
  have hcard_ker : Fintype.card (LinearMap.ker L) ≤ 2 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
    simp only [ZMod.card] at hc
    rw [hc]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hker_le
  have ha_ker : a ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, polarizedDerivLinear_apply]; exact polarizedDeriv_self F a
  intro x hx; by_contra hne
  have hx_ker : x ∈ LinearMap.ker L := by rwa [LinearMap.mem_ker, polarizedDerivLinear_apply]
  have hnx0 : x ≠ 0 := fun h ↦ hne (Or.inl h)
  have hnxa : x ≠ a := fun h ↦ hne (Or.inr h)
  let s : Finset (LinearMap.ker L) := {⟨0, Submodule.zero_mem _⟩, ⟨a, ha_ker⟩, ⟨x, hx_ker⟩}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hnxa.symm]
    · simp [ha.symm, hnx0.symm]
  have hs_le : s.card ≤ Fintype.card (LinearMap.ker L) := Finset.card_le_univ s
  omega

/-- All 13 Banff 6-bit quadratic functions are Almost Perfect Nonlinear (APN). -/
theorem isAlmostPerfectNonlinear_banffList (i : Fin 13) :
    IsAlmostPerfectNonlinear (banffList i) := by
  have hcheck : withBanffCoeffs B6.zero B6.one B6.wPow mkRowsFrom15 i = true := by
    have h := banff_check_all13; rw [List.all_eq_true] at h; exact h i (List.mem_finRange i)
  have hF : banffList i = quadHomogVecFun f64Basis (banffCoeff i) :=
    banffList_eq_quadHomogVecFun i
  fin_cases i
  all_goals
    dsimp only [withBanffCoeffs] at hcheck
    refine apn_of_mkRowsFrom15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ hcheck
    rw [hF]; congr 1
    simp only [banffCoeff, withBanffCoeffs, b6ToF64_zero, b6ToF64_one, b6ToF64_wPow]

/-- The 6-bit Kim mapping is Almost Perfect Nonlinear (APN). -/
theorem isAlmostPerfectNonlinear_kimMap : IsAlmostPerfectNonlinear kimMap :=
  banffList_four_eq_kimMap ▸ isAlmostPerfectNonlinear_banffList 4

/-- The 6-bit Kim mapping has vectorial algebraic degree equal to $2$. -/
theorem vecBoolDeg_kimMap_eq_two : vecBoolDeg kimMap = 2 := by
  refine le_antisymm (banffList_four_eq_kimMap ▸ vecBoolDeg_banffList_le_two 4) ?_
  by_contra hlt
  have hle1 : vecBoolDeg kimMap ≤ 1 := by omega
  have hapn := (isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two
    (by decide) (by omega)).mp isAlmostPerfectNonlinear_kimMap
  have hpd := polarizedDeriv_eq_zero_of_vecBoolDeg_le_one hle1 (Pi.single 1 1) (Pi.single 0 1)
  have h01 := hapn (Pi.single 0 1) (fun h ↦ by have h0 := congrFun h 0; simp at h0)
    (Pi.single 1 1) hpd
  rcases h01 with h | h <;> have h1 := congrFun h 1 <;> simp at h1

end BanffAPNVerification

section GeneralizedOpenButterfly

/-- Exponent $e$ satisfying $3e \equiv 1 \pmod m$ whenever $\gcd(3, m) = 1$. -/
def cubeInvExp (m : ℕ) : ℕ := if m % 3 = 1 then (2 * m + 1) / 3 else (m + 1) / 3

lemma cubeInvExp_pos {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime 3 m) : 0 < cubeInvExp m := by
  have hndvd : ¬ 3 ∣ m := fun h ↦ by
    have h1 := Nat.dvd_gcd (dvd_refl 3) h; rw [hcop.gcd_eq_one] at h1; omega
  rw [cubeInvExp]; split_ifs <;> omega

lemma mul_cubeInvExp_eq {m : ℕ} (hcop : Nat.Coprime 3 m) :
    ∃ k : ℕ, 3 * cubeInvExp m = 1 + k * m := by
  have hndvd : ¬ 3 ∣ m := fun h ↦ by
    have h1 := Nat.dvd_gcd (dvd_refl 3) h; rw [hcop.gcd_eq_one] at h1; omega
  rw [cubeInvExp]
  by_cases h1 : m % 3 = 1
  · exact ⟨2, by simp [h1]; omega⟩
  · exact ⟨1, by simp [h1]; omega⟩

/-- Explicit inverse $x \mapsto x^{3^{-1}}$ of the cubing map $x \mapsto x^3$ over a finite field
$K$ with $\gcd(3, |K| - 1) = 1$. -/
def cubeInv (K : Type*) [Field K] [Fintype K] (x : K) : K :=
  x ^ cubeInvExp (Fintype.card K - 1)

lemma cubeInv_def (K : Type*) [Field K] [Fintype K] (x : K) :
    cubeInv K x = x ^ cubeInvExp (Fintype.card K - 1) := rfl

/-- Right-inverse identity $(x^{3^{-1}})^3 = x$ whenever $\gcd(3, |K| - 1) = 1$. -/
theorem pow_three_cubeInv {K : Type*} [Field K] [Fintype K]
    (hcop : Nat.Coprime 3 (Fintype.card K - 1)) (x : K) :
    (cubeInv K x) ^ 3 = x := by
  classical
  have hm : 0 < Fintype.card K - 1 := tsub_pos_of_lt Fintype.one_lt_card
  have hexp : 0 < cubeInvExp (Fintype.card K - 1) := cubeInvExp_pos hm hcop
  rcases mul_cubeInvExp_eq hcop with ⟨k, hk⟩
  rw [cubeInv_def, ← pow_mul, mul_comm _ 3, hk, pow_add, pow_one, mul_comm k, pow_mul]
  by_cases hx : x = 0
  · subst hx; rw [zero_pow hm.ne']; cases k <;> simp
  · rw [FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one]

/-- Left-inverse identity $(x^3)^{3^{-1}} = x$ whenever $\gcd(3, |K| - 1) = 1$. -/
theorem cubeInv_pow_three {K : Type*} [Field K] [Fintype K]
    (hcop : Nat.Coprime 3 (Fintype.card K - 1)) (x : K) :
    cubeInv K (x ^ 3) = x := by
  rw [cubeInv_def, ← pow_mul, mul_comm 3, pow_mul]
  exact pow_three_cubeInv hcop x

/-- For every odd $k$, $\gcd(3, 2^k - 1) = 1$. -/
theorem coprime_three_two_pow_sub_one_of_odd {k : ℕ} (hk : Odd k) :
    Nat.Coprime 3 (2 ^ k - 1) := by
  rcases hk with ⟨m, rfl⟩
  have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, show 2 ^ 2 = 4 by norm_num,
        Nat.mul_mod, ih]
  have hpos : 2 ≤ 2 ^ (2 * m + 1) :=
    (pow_one 2).symm ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hndvd : ¬ 3 ∣ (2 ^ (2 * m + 1) - 1) := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd

/-- $\gcd(3, |\mathbb{F}_{2^3}| - 1) = 1$. -/
theorem coprime_three_card_f8_sub_one : Nat.Coprime 3 (Fintype.card F8 - 1) := by
  rw [card_f8]; decide

/-- Round function $T_y(x) = (x + \alpha y)^3 + \beta y^3$ of the generalized open butterfly. -/
def butterflyRound {K : Type*} [Field K] (α β y x : K) : K := (x + α * y) ^ 3 + β * y ^ 3

lemma butterflyRound_def {K : Type*} [Field K] (α β y x : K) :
    butterflyRound α β y x = (x + α * y) ^ 3 + β * y ^ 3 := rfl

/-- Inverse round function $T_y^{-1}(x) = (x + \beta y^3)^{1/3} + \alpha y$ of the generalized open
butterfly over a finite field of characteristic $2$. -/
def butterflyRoundInv {K : Type*} [Field K] [Fintype K] (α β y x : K) : K :=
  cubeInv K (x + β * y ^ 3) + α * y

lemma butterflyRoundInv_def {K : Type*} [Field K] [Fintype K] (α β y x : K) :
    butterflyRoundInv α β y x = cubeInv K (x + β * y ^ 3) + α * y := rfl

/-- Left inverse identity $T_y^{-1}(T_y(x)) = x$ in characteristic $2$. -/
theorem butterflyRoundInv_butterflyRound {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcop : Nat.Coprime 3 (Fintype.card K - 1)) (α β y x : K) :
    butterflyRoundInv α β y (butterflyRound α β y x) = x := by
  rw [butterflyRoundInv_def, butterflyRound_def, add_assoc, add_self_of_algebra_zmod2, add_zero,
    cubeInv_pow_three hcop, add_assoc, add_self_of_algebra_zmod2, add_zero]

/-- Right inverse identity $T_y(T_y^{-1}(x)) = x$ in characteristic $2$. -/
theorem butterflyRound_butterflyRoundInv {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcop : Nat.Coprime 3 (Fintype.card K - 1)) (α β y x : K) :
    butterflyRound α β y (butterflyRoundInv α β y x) = x := by
  rw [butterflyRound_def, butterflyRoundInv_def, add_assoc, add_self_of_algebra_zmod2, add_zero,
    pow_three_cubeInv hcop, add_assoc, add_self_of_algebra_zmod2, add_zero]

/-- Branch-swapped generalized open butterfly
$(x, y) \mapsto (T_{T_y^{-1}(x)}(y),\, T_y^{-1}(x))$ on $K \times K$. -/
def openButterfly {K : Type*} [Field K] [Fintype K] (α β : K) (p : K × K) : K × K :=
  (butterflyRound α β (butterflyRoundInv α β p.2 p.1) p.2, butterflyRoundInv α β p.2 p.1)

lemma openButterfly_def {K : Type*} [Field K] [Fintype K] (α β : K) (p : K × K) :
    openButterfly α β p =
      (butterflyRound α β (butterflyRoundInv α β p.2 p.1) p.2, butterflyRoundInv α β p.2 p.1) := rfl

/-- Literal unswapped open butterfly formula $(x, y) \mapsto (T_y^{-1}(x),\, T_{T_y^{-1}(x)}(y))$
printed in the paper text. -/
def openButterflyRaw {K : Type*} [Field K] [Fintype K] (α β : K) (p : K × K) : K × K :=
  (butterflyRoundInv α β p.2 p.1, butterflyRound α β (butterflyRoundInv α β p.2 p.1) p.2)

lemma openButterflyRaw_def {K : Type*} [Field K] [Fintype K] (α β : K) (p : K × K) :
    openButterflyRaw α β p =
      (butterflyRoundInv α β p.2 p.1, butterflyRound α β (butterflyRoundInv α β p.2 p.1) p.2) := rfl

/-- The literal unswapped formula equals the branch swap composed with the Feistel open
butterfly. -/
theorem openButterflyRaw_eq_swap_comp_openButterfly {K : Type*} [Field K] [Fintype K]
    (α β : K) (p : K × K) :
    openButterflyRaw α β p = Prod.swap (openButterfly α β p) := rfl

/-- The branch-swapped generalized open butterfly
`Papers.arxiv_2103_00078.openButterfly α β` is an involution whenever
$\gcd(3, |K| - 1) = 1$ and $\mathrm{char}(K) = 2$. -/
theorem openButterfly_involutive {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcop : Nat.Coprime 3 (Fintype.card K - 1)) (α β : K) :
    Function.Involutive (openButterfly α β) := by
  rintro ⟨x, y⟩
  simp only [openButterfly_def]
  have h1 : butterflyRoundInv α β (butterflyRoundInv α β y x)
      (butterflyRound α β (butterflyRoundInv α β y x) y) = y :=
    butterflyRoundInv_butterflyRound hcop α β (butterflyRoundInv α β y x) y
  rw [h1, butterflyRound_butterflyRoundInv hcop α β y x]

/-- The branch-swapped generalized open butterfly is bijective whenever $\gcd(3, |K| - 1) = 1$
and $\mathrm{char}(K) = 2$. -/
theorem openButterfly_bijective {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcop : Nat.Coprime 3 (Fintype.card K - 1)) (α β : K) :
    Function.Bijective (openButterfly α β) :=
  (openButterfly_involutive hcop α β).bijective

private lemma f8_cubeInv_eq_pow_five (x : F8) : cubeInv F8 x = x ^ 5 := by
  rw [cubeInv_def, card_f8]; rfl

private lemma f8Gen_inv_eq : f8Gen⁻¹ = f8Gen ^ 2 + 1 := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc f8Gen * (f8Gen ^ 2 + 1) = (f8Gen ^ 3 + f8Gen) := by ring
    _ = (f8Gen + f8Gen) + 1 := by rw [f8Gen_cube]; ring
    _ = 1 := by rw [add_self_of_algebra_zmod2, zero_add]

/-- Counterexample over $\mathbb{F}_{2^3}$: for $\alpha = \mathrm{f8Gen}$ ($\alpha \neq 0$,
$\mathrm{Tr}(\alpha) = 0$) and both $\beta = 1$ and $\beta = \alpha^3 + \alpha^{-1}$, the
literal unswapped formula `Papers.arxiv_2103_00078.openButterflyRaw` is not an involution
(failing on $(0, 1)$), whereas the branch-swapped `Papers.arxiv_2103_00078.openButterfly` is an
involution. -/
theorem not_involutive_openButterflyRaw_f8 :
    let α : F8 := f8Gen
    let β₁ : F8 := 1
    let β₂ : F8 := α ^ 3 + α⁻¹
    α ≠ 0 ∧ Algebra.trace (ZMod 2) F8 α = 0 ∧
      openButterflyRaw α β₁ (openButterflyRaw α β₁ (0, 1)) ≠ (0, 1) ∧
      ¬ Function.Involutive (openButterflyRaw α β₁) ∧
      Function.Involutive (openButterfly α β₁) ∧
      openButterflyRaw α β₂ (openButterflyRaw α β₂ (0, 1)) ≠ (0, 1) ∧
      ¬ Function.Involutive (openButterflyRaw α β₂) ∧
      Function.Involutive (openButterfly α β₂) := by
  dsimp only
  have h2z : ∀ u : F8, u + u = 0 := add_self_of_algebra_zmod2
  have hpow4 : f8Gen ^ 4 = f8Gen ^ 2 + f8Gen := by
    calc f8Gen ^ 4 = f8Gen * f8Gen ^ 3 := by ring
      _ = f8Gen ^ 2 + f8Gen := by rw [f8Gen_cube]; ring
  have hpow5 : f8Gen ^ 5 = f8Gen ^ 2 + f8Gen + 1 := by
    calc f8Gen ^ 5 = f8Gen * f8Gen ^ 4 := by ring
      _ = f8Gen ^ 3 + f8Gen ^ 2 := by rw [hpow4]; ring
      _ = f8Gen ^ 2 + f8Gen + 1 := by rw [f8Gen_cube]; ring
  have hpow6 : f8Gen ^ 6 = f8Gen ^ 2 + 1 := by
    calc f8Gen ^ 6 = f8Gen * f8Gen ^ 5 := by ring
      _ = f8Gen ^ 3 + f8Gen ^ 2 + f8Gen := by rw [hpow5]; ring
      _ = (f8Gen + f8Gen) + f8Gen ^ 2 + 1 := by rw [f8Gen_cube]; ring
      _ = f8Gen ^ 2 + 1 := by rw [h2z, zero_add]
  have hpow7 : f8Gen ^ 7 = 1 := by
    calc f8Gen ^ 7 = f8Gen * f8Gen ^ 6 := by ring
      _ = f8Gen ^ 3 + f8Gen := by rw [hpow6]; ring
      _ = (f8Gen + f8Gen) + 1 := by rw [f8Gen_cube]; ring
      _ = 1 := by rw [h2z, zero_add]
  have hraw1 : openButterflyRaw f8Gen 1 (openButterflyRaw f8Gen 1 (0, 1)) ≠ (0, 1) := by
    have hstep1 : openButterflyRaw f8Gen (1 : F8) (0, 1) = (f8Gen + 1, f8Gen ^ 2 + f8Gen) := by
      rw [openButterflyRaw_def]
      have hu : butterflyRoundInv f8Gen (1 : F8) 1 0 = f8Gen + 1 := by
        rw [butterflyRoundInv_def, f8_cubeInv_eq_pow_five]; simp [one_pow, zero_add]; ring
      have hv : butterflyRound f8Gen (1 : F8) (f8Gen + 1) 1 = f8Gen ^ 2 + f8Gen := by
        rw [butterflyRound_def]
        have h15 : 1 + f8Gen * (f8Gen + 1) = f8Gen ^ 5 := by rw [hpow5]; ring
        calc (1 + f8Gen * (f8Gen + 1)) ^ 3 + 1 * (f8Gen + 1) ^ 3
            = (f8Gen ^ 5) ^ 3 + (f8Gen ^ 3) ^ 3 := by rw [h15, f8Gen_cube]; ring
          _ = f8Gen * (f8Gen ^ 7) ^ 2 + f8Gen ^ 2 * f8Gen ^ 7 := by ring
          _ = f8Gen ^ 2 + f8Gen := by rw [hpow7, one_pow, mul_one, mul_one]; ring
      rw [hu, hv]
    rw [hstep1]; intro heq; have hfst := congrArg Prod.fst heq
    rw [openButterflyRaw_def] at hfst; dsimp only at hfst
    rw [butterflyRoundInv_def, f8_cubeInv_eq_pow_five] at hfst
    have harg : (f8Gen + 1) + 1 * (f8Gen ^ 2 + f8Gen) ^ 3 = f8Gen ^ 2 := by
      calc (f8Gen + 1) + 1 * (f8Gen ^ 2 + f8Gen) ^ 3
          = (f8Gen + 1) + f8Gen ^ 5 * f8Gen ^ 7 := by rw [one_mul, ← hpow4]; ring
        _ = (f8Gen + f8Gen) + (1 + 1) + f8Gen ^ 2 := by rw [hpow7, mul_one, hpow5]; ring
        _ = f8Gen ^ 2 := by rw [h2z, h2z, zero_add, zero_add]
    have hres : (f8Gen ^ 2) ^ 5 + f8Gen * (f8Gen ^ 2 + f8Gen) = f8Gen ^ 2 := by
      calc (f8Gen ^ 2) ^ 5 + f8Gen * (f8Gen ^ 2 + f8Gen)
          = f8Gen ^ 3 * f8Gen ^ 7 + (f8Gen ^ 3 + f8Gen ^ 2) := by ring
        _ = (f8Gen + f8Gen) + (1 + 1) + f8Gen ^ 2 := by rw [hpow7, mul_one, f8Gen_cube]; ring
        _ = f8Gen ^ 2 := by rw [h2z, h2z, zero_add, zero_add]
    rw [harg, hres] at hfst; exact pow_ne_zero 2 f8Gen_ne_zero hfst
  have hbeta2 : f8Gen ^ 3 + f8Gen⁻¹ = f8Gen ^ 4 := by
    rw [f8Gen_cube, f8Gen_inv_eq, hpow4]
    calc (f8Gen + 1) + (f8Gen ^ 2 + 1) = (1 + 1) + f8Gen ^ 2 + f8Gen := by ring
      _ = f8Gen ^ 2 + f8Gen := by rw [h2z, zero_add]
  have hraw2 : openButterflyRaw f8Gen (f8Gen ^ 3 + f8Gen⁻¹)
      (openButterflyRaw f8Gen (f8Gen ^ 3 + f8Gen⁻¹) (0, 1)) ≠ (0, 1) := by
    rw [hbeta2]
    have hstep1 : openButterflyRaw f8Gen (f8Gen ^ 4) (0, 1) = (f8Gen ^ 5, f8Gen) := by
      rw [openButterflyRaw_def]
      have hu : butterflyRoundInv f8Gen (f8Gen ^ 4) 1 0 = f8Gen ^ 5 := by
        rw [butterflyRoundInv_def, f8_cubeInv_eq_pow_five, one_pow, mul_one, zero_add]
        calc (f8Gen ^ 4) ^ 5 + f8Gen * 1 = f8Gen ^ 6 * (f8Gen ^ 7) ^ 2 + f8Gen := by ring
          _ = (f8Gen ^ 2 + 1) + f8Gen := by rw [hpow7, one_pow, mul_one, hpow6]
          _ = f8Gen ^ 5 := by rw [hpow5]; ring
      have hv : butterflyRound f8Gen (f8Gen ^ 4) (f8Gen ^ 5) 1 = f8Gen := by
        rw [butterflyRound_def]
        have h16 : 1 + f8Gen * f8Gen ^ 5 = f8Gen ^ 2 := by
          calc 1 + f8Gen * f8Gen ^ 5 = 1 + f8Gen ^ 6 := by ring
            _ = (1 + 1) + f8Gen ^ 2 := by rw [hpow6]; ring
            _ = f8Gen ^ 2 := by rw [h2z, zero_add]
        calc (1 + f8Gen * f8Gen ^ 5) ^ 3 + f8Gen ^ 4 * (f8Gen ^ 5) ^ 3
            = f8Gen ^ 6 + f8Gen ^ 5 * (f8Gen ^ 7) ^ 2 := by rw [h16]; ring
          _ = (f8Gen ^ 2 + f8Gen ^ 2) + (1 + 1) + f8Gen := by
              rw [hpow7, one_pow, mul_one, hpow6, hpow5]; ring
          _ = f8Gen := by rw [h2z, h2z, zero_add, zero_add]
      rw [hu, hv]
    rw [hstep1]; intro heq; have hfst := congrArg Prod.fst heq
    rw [openButterflyRaw_def] at hfst; dsimp only at hfst
    rw [butterflyRoundInv_def, f8_cubeInv_eq_pow_five] at hfst
    have harg : f8Gen ^ 5 + f8Gen ^ 4 * f8Gen ^ 3 = f8Gen ^ 4 := by
      calc f8Gen ^ 5 + f8Gen ^ 4 * f8Gen ^ 3 = f8Gen ^ 5 + f8Gen ^ 7 := by ring
        _ = f8Gen ^ 2 + f8Gen + (1 + 1) := by rw [hpow5, hpow7]; ring
        _ = f8Gen ^ 4 := by rw [h2z, add_zero, hpow4]
    have hres : (f8Gen ^ 4) ^ 5 + f8Gen * f8Gen = 1 := by
      calc (f8Gen ^ 4) ^ 5 + f8Gen * f8Gen = f8Gen ^ 6 * (f8Gen ^ 7) ^ 2 + f8Gen ^ 2 := by ring
        _ = (f8Gen ^ 2 + f8Gen ^ 2) + 1 := by rw [hpow7, one_pow, mul_one, hpow6]; ring
        _ = 1 := by rw [h2z, zero_add]
    rw [harg, hres] at hfst; exact one_ne_zero hfst
  exact ⟨f8Gen_ne_zero, trace_f8Gen, hraw1, fun h ↦ hraw1 (h (0, 1)),
    openButterfly_involutive coprime_three_card_f8_sub_one f8Gen 1,
    hraw2, fun h ↦ hraw2 (h (0, 1)),
    openButterfly_involutive coprime_three_card_f8_sub_one f8Gen (f8Gen ^ 3 + f8Gen⁻¹)⟩

end GeneralizedOpenButterfly

end Papers.arxiv_2103_00078
