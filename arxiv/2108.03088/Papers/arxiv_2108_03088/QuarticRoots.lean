module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haode Yan, Yongbo Xia, Chunlei Li, Tor
   Helleseth, Maosheng Xiong, Jinquan Luo, "The Differential Spectrum of the Power Mapping
   x^{p^n-3}", arXiv:2108.03088 (v1), https://arxiv.org/abs/2108.03088, DOI:
   https://doi.org/10.1109/tit.2022.3162334. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_03088.CharacterSums

/-!
# Auxiliary Quartic Polynomials $g_b(X)$ and Root Multiplicities over $\mathbb{F}_{p^n}$

This module formalizes the auxiliary quartic polynomial family
$g_b(X) = X^4 + 2 X^3 + X^2 + 2 b^{-1} X + b^{-1}$ and its root-counting theory over finite fields
of odd characteristic for the differential spectrum of $x \mapsto x^{p^n - 3}$:

1. **Auxiliary quartic $g_b(X)$ and distinct-root count $T_b$**:
   `quarticAuxPoly` ($g_b$), monicity and degree $4$, nonvanishing at $0$ and $-1$ for
   $b \neq 0$, the affine involution symmetry $g_b(-x - 1) = g_{-b}(x)$, and
   `quarticAuxRootCount` ($T_b$) satisfying $T_b \le 4$ and $T_{-b} = T_b$.
2. **Unit-shift derivative reduction and $(p, n) = (3, 1)$ counterexamples**:
   parity symmetry $N(-b) = N(b)$, exact evaluation $N(0) = 1$, reduction of the unit-shift
   discrete derivative of $x \mapsto x^{-2}$ (and of $x \mapsto x^{p^n - 3}$ when $p^n > 3$) to
   $T_b$ via $N(b) = T_b$ for $b \notin \{0, \pm 1\}$ and $N(\pm 1) = 1 + T_{\pm 1}$, plus
   explicit counterexamples on $\mathbb{F}_3$ showing $N(0) = 3 \neq 1$ and
   $N(1) = 0 \neq 1 + T_1$.
3. **Exact five-branch evaluation of $T_1$**:
   independence of $\eta(-1 + 2 s)$ from the choice of square root $s^2 = 2$ when $\eta(-7) = 1$,
   explicit evaluation of $T_1$ across all five arithmetic regimes over $\mathbb{F}_{p^n}$ for all
   odd primes $p \ge 3$ and $n > 0$ (including $(p, n) = (3, 1)$), and exact `iff`
   characterizations of $T_1 = k$ for each $k \in \{0, 1, 2, 3, 4\}$.
4. **Quartic and base-field parity criteria for $\eta(-1 + 2\sqrt{2}) = 1$**:
   equivalence with solvability of $X^4 + 2 X^2 - 7 = 0$ in characteristic $\neq 2, 7$, and
   reduction to $\mathbb{F}_p$ (when $(\frac{2}{p}) = 1$) or $\mathbb{F}_{p^2}$ and $4 \mid n$
   (when $(\frac{2}{p}) = -1$) via Frobenius action and Euler's criterion.
5. **Multiple roots of $g_b(X)$ and characterization of $T_b = 3$**:
   characterization of multiple roots of $g_b(X)$ for
   $b \in \mathbb{F}_{p^n} \setminus \{0, \pm 1\}$ (pointwise, fixed-$b$, and existential-over-$b$,
   plus a fixed-$b$ sharpness witness at $b = 2$ on $\mathbb{F}_{13}$), exact characterization of
   $T_b = 3$, and simplicity of all roots of $g_b$ whenever $b \neq 0$ and $T_b = 2$.

## Main declarations

- `quarticAuxPoly`, `quarticAuxRootCount`,
  `eval_quarticAuxPoly_neg_sub_one`, `quarticAuxRootCount_le_four`,
  `quarticAuxRootCount_neg`, `quarticAuxRootCount_ringEquiv`:
  auxiliary quartic $g_b(X)$ and root count $T_b$.
- `diffEntry_invSqMap_one_zero`, `diffEntry_invSqMap_one_of_ne`,
  `diffEntry_invSqMap_one_one`, `diffEntry_invSqMap_one_neg_one`,
  `diffEntry_powerSubThree_one_zero`, `diffEntry_powerSubThree_one_of_ne`,
  `diffEntry_powerSubThree_one_one`, `diffEntry_powerSubThree_one_neg_one`,
  `diffEntry_powerSubThree_three_one_zero`,
  `diffEntry_powerSubThree_three_one_one`:
  unit-shift derivative reductions and $(3, 1)$ boundary counterexamples.
- `quadChar_neg_one_add_two_mul_eq_sub`,
  `exists_sq_eq_two_quadChar_eq_one_iff_forall`,
  `not_exists_sq_eq_two_quadChar_eq_one_iff`, `quarticAuxRootCount_one`,
  `quarticAuxRootCount_one_eq_four_iff`,
  `quarticAuxRootCount_one_eq_three_iff`,
  `quarticAuxRootCount_one_eq_two_iff`,
  `quarticAuxRootCount_one_eq_one_iff`,
  `quarticAuxRootCount_one_eq_zero_iff`:
  five-branch formula and `iff` characterizations for $T_1$.
- `exists_sq_eq_two_quadChar_eq_one_iff_quartic`,
  `exists_sq_eq_two_quadChar_galoisField_of_zmod_one`,
  `even_of_quadChar_two_galoisField_of_zmod_neg_one`,
  `exists_sq_eq_two_quadChar_galoisField_of_zmod_neg_one`:
  quartic polynomial and extension-degree parity criteria for $\eta(-1 + 2\sqrt{2}) = 1$.
- `one_lt_rootMultiplicity_quarticAuxPoly_iff`,
  `one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff`,
  `exists_one_lt_rootMultiplicity_quarticAuxPoly_iff`,
  `exists_ne_and_one_lt_rootMultiplicity_quarticAuxPoly_iff`,
  `not_exists_one_lt_rootMultiplicity_quarticAuxPoly_thirteen_two`,
  `quarticAuxRootCount_eq_three_iff`,
  `rootMultiplicity_quarticAuxPoly_le_one_of_quarticAuxRootCount_eq_two`:
  multiple-root classification, $T_b = 3$ characterization, and simplicity when $T_b = 2$.

## Source correspondence

- `main.tex` (`arXiv:2108.03088v1`):
  - Eq. (24): `quarticAuxPoly`, `quarticAuxPoly_def`,
    `eval_quarticAuxPoly`, `monic_quarticAuxPoly`,
    `natDegree_quarticAuxPoly`, `quarticAuxPoly_ne_zero`,
    `eval_quarticAuxPoly_zero_ne_zero`,
    `eval_quarticAuxPoly_neg_one_ne_zero`, `quarticAuxRootCount`,
    `quarticAuxRootCount_def`, `quarticAuxRootCount_le_four`.
  - Eq. (26): `eval_quarticAuxPoly_neg_sub_one`,
    `quarticAuxRootCount_neg`, `quarticAuxRootCount_ringEquiv`.
  - Eqs. (23) and (25): `diffEntry_invSqMap_one_neg`,
    `diffEntry_powerSubThree_one_neg`,
    `discreteDeriv_invSqMap_eq_zero_iff`, `diffEntry_invSqMap_one_zero`,
    `discreteDeriv_invSqMap_eq_iff_eval_quarticAuxPoly`,
    `diffEntry_invSqMap_one_of_ne`, `diffEntry_invSqMap_one_one`,
    `diffEntry_invSqMap_one_neg_one`, `diffEntry_powerSubThree_one_zero`,
    `diffEntry_powerSubThree_one_of_ne`, `diffEntry_powerSubThree_one_one`,
    `diffEntry_powerSubThree_one_neg_one`.
  - Lemma 4: `quadChar_neg_one_add_two_mul_eq_sub`,
    `exists_sq_eq_two_quadChar_eq_one_iff_forall`,
    `not_exists_sq_eq_two_quadChar_eq_one_iff`,
    `quarticAuxRootCount_one_of_quadChar_two_neg_one`,
    `quarticAuxRootCount_one_of_quadChar_split_neg_one`,
    `quarticAuxRootCount_one_seven_of_odd`,
    `quarticAuxRootCount_one_seven_of_even`,
    `quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one`,
    `quarticAuxRootCount_one_of_quadChar_split_one`,
    `quarticAuxRootCount_one`, `quarticAuxRootCount_one_eq_four_iff`,
    `quarticAuxRootCount_one_eq_three_iff`,
    `quarticAuxRootCount_one_eq_two_iff`,
    `quarticAuxRootCount_one_eq_one_iff`,
    `quarticAuxRootCount_one_eq_zero_iff`.
  - Remark 3: `exists_sq_eq_two_quadChar_eq_one_iff_quartic`,
    `exists_sq_eq_two_quadChar_eq_one_iff_quartic_of_quadChar_neg_seven`,
    `exists_sq_eq_two_quadChar_galoisField_of_zmod_one`,
    `even_of_quadChar_two_galoisField_of_zmod_neg_one`,
    `exists_sq_eq_two_quadChar_galoisField_of_zmod_neg_one`.
  - Lemma 10: `eval_derivative_quarticAuxPoly`,
    `one_lt_rootMultiplicity_quarticAuxPoly_iff`,
    `one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff`,
    `exists_one_lt_rootMultiplicity_quarticAuxPoly_iff`,
    `exists_ne_and_one_lt_rootMultiplicity_quarticAuxPoly_iff`,
    `not_exists_one_lt_rootMultiplicity_quarticAuxPoly_thirteen_two`.
  - Lemma 11: `quarticAuxRootCount_eq_three_iff`,
    `rootMultiplicity_quarticAuxPoly_le_one_of_quarticAuxRootCount_eq_two`.

## Formalization notes

- In Eqs. (23) and (25), rewriting $x^{p^n - 3} = x^{-2}$ globally on $\mathbb{F}_{p^n}$ requires
  $p^n > 3$: at $(p, n) = (3, 1)$, $x^{3^1 - 3} = x^0 = 1$, giving $N(0) = 3 \neq 1$ and
  $N(1) = 0 \neq 1 + T_1$ (`diffEntry_powerSubThree_three_one_zero_ne_one`,
  `diffEntry_powerSubThree_three_one_one_ne`).
- In Lemma 10, $p \neq 7 \wedge \eta(-3) = 1$ characterizes the existence of *some*
  $b \notin \{0, \pm 1\}$ for which $g_b$ has a multiple root; for a fixed $b$, one also needs
  $b = -3 s$ with $s^2 = -3$, as witnessed at $b = 2$ on $\mathbb{F}_{13}$
  (`not_exists_one_lt_rootMultiplicity_quarticAuxPoly_thirteen_two`).
-/

public section

namespace Papers.arxiv_2108_03088

open FiniteField

/-! ### 1. Auxiliary Quartic Polynomial $g_b(X)$ and Root Count $T_b$ -/

section QuarticAuxPoly

/-- The auxiliary monic quartic polynomial
$g_b(X) = X^4 + 2 X^3 + X^2 + 2 b^{-1} X + b^{-1} \in F[X]$ over a field $F$. -/
noncomputable def quarticAuxPoly {F : Type*} [Field F] (b : F) : Polynomial F :=
  Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
    Polynomial.C (2 * b⁻¹) * Polynomial.X + Polynomial.C b⁻¹

/-- Definitional unfolding of `quarticAuxPoly`. -/
theorem quarticAuxPoly_def {F : Type*} [Field F] (b : F) :
    quarticAuxPoly b =
      Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C (2 * b⁻¹) * Polynomial.X + Polynomial.C b⁻¹ := by rfl

/-- Pointwise evaluation of `quarticAuxPoly` at $x \in F$. -/
@[simp, grind =]
theorem eval_quarticAuxPoly {F : Type*} [Field F] (b x : F) :
    (quarticAuxPoly b).eval x = x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * b⁻¹ * x + b⁻¹ := by
  simp only [quarticAuxPoly_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- The polynomial `quarticAuxPoly b` is monic for every $b \in F$. -/
theorem monic_quarticAuxPoly {F : Type*} [Field F] (b : F) :
    (quarticAuxPoly b).Monic := by
  rw [quarticAuxPoly_def]; monicity!

/-- The natural degree of `quarticAuxPoly b` is $4$ for every $b \in F$. -/
@[simp, grind =]
theorem natDegree_quarticAuxPoly {F : Type*} [Field F] (b : F) :
    (quarticAuxPoly b).natDegree = 4 := by
  rw [quarticAuxPoly_def]; compute_degree!

/-- For every $b \in F$, `quarticAuxPoly b` is nonzero. -/
theorem quarticAuxPoly_ne_zero {F : Type*} [Field F] (b : F) :
    quarticAuxPoly b ≠ 0 :=
  (monic_quarticAuxPoly b).ne_zero

/-- For nonzero $b \in F^\times$, $0$ is not a root of `quarticAuxPoly b`. -/
theorem eval_quarticAuxPoly_zero_ne_zero {F : Type*} [Field F] {b : F} (hb : b ≠ 0) :
    (quarticAuxPoly b).eval 0 ≠ 0 := by
  rw [eval_quarticAuxPoly]; simpa using inv_ne_zero hb

/-- For nonzero $b \in F^\times$, $-1$ is not a root of `quarticAuxPoly b`. -/
theorem eval_quarticAuxPoly_neg_one_ne_zero {F : Type*} [Field F] {b : F} (hb : b ≠ 0) :
    (quarticAuxPoly b).eval (-1) ≠ 0 := by
  rw [eval_quarticAuxPoly, show (-1 : F) ^ 4 + 2 * (-1) ^ 3 + (-1) ^ 2 + 2 * b⁻¹ * (-1) + b⁻¹ =
    -b⁻¹ by ring]
  exact neg_ne_zero.mpr (inv_ne_zero hb)

/-- Affine involution symmetry $g_b(-x - 1) = g_{-b}(x)$ of `quarticAuxPoly`. -/
theorem eval_quarticAuxPoly_neg_sub_one {F : Type*} [Field F] (b x : F) :
    (quarticAuxPoly b).eval (-x - 1) = (quarticAuxPoly (-b)).eval x := by
  rw [eval_quarticAuxPoly, eval_quarticAuxPoly, inv_neg]; ring

/-- The number $T_b = |\{x \in F : g_b(x) = 0\}|$ of distinct roots in $F$ of
`quarticAuxPoly b`. -/
noncomputable def quarticAuxRootCount {F : Type*} [Field F] (b : F) : ℕ :=
  Nat.card {x : F // (quarticAuxPoly b).eval x = 0}

/-- Definitional unfolding of `quarticAuxRootCount`. -/
theorem quarticAuxRootCount_def {F : Type*} [Field F] (b : F) :
    quarticAuxRootCount b = Nat.card {x : F // (quarticAuxPoly b).eval x = 0} := by rfl

/-- For every $b \in F$ over a finite field $F$, `quarticAuxPoly b` has at most $4$
distinct roots in $F$. -/
theorem quarticAuxRootCount_le_four {F : Type*} [Field F] [Finite F] (b : F) :
    quarticAuxRootCount b ≤ 4 := by
  classical
  let _ := Fintype.ofFinite F
  rw [quarticAuxRootCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun x : F ↦ (quarticAuxPoly b).eval x = 0) ⊆
      (quarticAuxPoly b).roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (quarticAuxPoly_ne_zero b)]
    exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_quarticAuxPoly b).le))

/-- Negation symmetry $T_{-b} = T_b$ of `quarticAuxRootCount`, induced by the affine
involution $x \mapsto -x - 1$. -/
theorem quarticAuxRootCount_neg {F : Type*} [Field F] (b : F) :
    quarticAuxRootCount (-b) = quarticAuxRootCount b := by
  rw [quarticAuxRootCount_def, quarticAuxRootCount_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨-x.1 - 1, by rw [eval_quarticAuxPoly_neg_sub_one, x.2]⟩
      invFun := fun x ↦ ⟨-x.1 - 1, by rw [eval_quarticAuxPoly_neg_sub_one, neg_neg, x.2]⟩
      left_inv := fun x ↦ Subtype.ext (by ring)
      right_inv := fun x ↦ Subtype.ext (by ring) }

/-- Any ring isomorphism $e : F \simeq+* E$ between fields preserves
`quarticAuxRootCount`. -/
theorem quarticAuxRootCount_ringEquiv {F E : Type*} [Field F] [Field E]
    (e : F ≃+* E) (b : F) :
    quarticAuxRootCount (e b) = quarticAuxRootCount b := by
  rw [quarticAuxRootCount_def, quarticAuxRootCount_def]
  have heval (x : F) : (quarticAuxPoly (e b)).eval (e x) = e ((quarticAuxPoly b).eval x) := by
    simp only [eval_quarticAuxPoly, map_add, map_mul, map_pow, map_inv₀, map_ofNat]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1,
        e.injective (by rw [map_zero, ← heval, e.apply_symm_apply, y.2])⟩
      invFun := fun x ↦ ⟨e x.1, by rw [heval, x.2, map_zero]⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }

end QuarticAuxPoly

/-! ### 2. Unit-Shift Derivative Reduction and $(p, n) = (3, 1)$ Counterexamples -/

section DerivativeReduction

/-- Parity symmetry $\delta_{x \mapsto x^{-2}}(1, -b) = \delta_{x \mapsto x^{-2}}(1, b)$ of the
unit-shift difference multiplicity of `invSqMap` over any field. -/
theorem diffEntry_invSqMap_one_neg {F : Type*} [Field F] (b : F) :
    diffEntry (invSqMap : F → F) 1 (-b) = diffEntry (invSqMap : F → F) 1 b :=
  diffEntry_neg_of_even invSqMap_neg 1 b

/-- Over $\mathbb{F}_{p^n}$ for any odd prime $p \neq 2$ and any $n \in \mathbb{N}$, the unit-shift
difference multiplicity of $x \mapsto x^{p^n - 3}$ satisfies
$\delta_F(1, -b) = \delta_F(1, b)$. -/
theorem diffEntry_powerSubThree_one_neg {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (b : GaloisField p n) :
    diffEntry (powerSubThree p n) 1 (-b) = diffEntry (powerSubThree p n) 1 b :=
  diffEntry_neg_of_even (powerSubThree_neg hp) 1 b

private lemma discreteDeriv_invSqMap_one_zero_val {F : Type*} [Field F] :
    discreteDeriv (invSqMap : F → F) 1 0 = 1 := by
  rw [discreteDeriv_def, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq]; norm_num

private lemma discreteDeriv_invSqMap_one_neg_one_val {F : Type*} [Field F] :
    discreteDeriv (invSqMap : F → F) 1 (-1) = -1 := by
  rw [discreteDeriv_def, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq]; norm_num

private lemma natCard_subtype_eq {α : Type*} (a : α) :
    Nat.card {x : α // x = a} = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨a, rfl⟩, fun y ↦ Subtype.ext y.2⟩

/-- Over any field $F$ of characteristic different from $2$, the unit-shift discrete derivative of
$x \mapsto x^{-2}$ vanishes at $x \in F$ if and only if $x = -2^{-1}$. -/
theorem discreteDeriv_invSqMap_eq_zero_iff {F : Type*} [Field F] (hF : ringChar F ≠ 2) (x : F) :
    discreteDeriv invSqMap 1 x = 0 ↔ x = -(2 : F)⁻¹ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [discreteDeriv_invSqMap_one_zero_val]
    exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ (inv_ne_zero h2 (neg_eq_zero.mp h.symm)).elim⟩
  rcases eq_or_ne x (-1) with rfl | hx1
  · rw [discreteDeriv_invSqMap_one_neg_one_val]
    refine ⟨fun h ↦ (neg_ne_zero.mpr one_ne_zero h).elim, fun h ↦ ?_⟩
    have hmul : (2 : F) * 1 = 2 * (2 : F)⁻¹ := congrArg (2 * ·) (neg_injective h)
    rw [mul_one, mul_inv_cancel₀ h2] at hmul
    exact (one_ne_zero (by linear_combination hmul)).elim
  rw [discreteDeriv_def, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq, sub_eq_zero, inv_inj]
  constructor
  · intro hsq
    have hlin : 2 * x + 1 = 0 := by linear_combination hsq
    rw [inv_eq_one_div]; field_simp; linear_combination hlin
  · rintro rfl
    rw [inv_eq_one_div]; field_simp; ring

/-- Over any field $F$ of characteristic different from $2$, the equation
$(x + 1)^{-2} - x^{-2} = 0$ has a unique solution in $F$, so
$\delta_{x \mapsto x^{-2}}(1, 0) = 1$. -/
theorem diffEntry_invSqMap_one_zero {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    diffEntry (invSqMap : F → F) 1 0 = 1 := by
  rw [diffEntry_def,
    Nat.card_congr (Equiv.subtypeEquivRight (discreteDeriv_invSqMap_eq_zero_iff hF))]
  exact natCard_subtype_eq _

/-- For $x \in F \setminus \{0, -1\}$ and $b \in F^\times$, the derivative equation
$(x + 1)^{-2} - x^{-2} = b$ is equivalent to $g_b(x) = 0$. -/
theorem discreteDeriv_invSqMap_eq_iff_eval_quarticAuxPoly {F : Type*} [Field F] {x b : F}
    (hx0 : x ≠ 0) (hx1 : x ≠ -1) (hb0 : b ≠ 0) :
    discreteDeriv invSqMap 1 x = b ↔ (quarticAuxPoly b).eval x = 0 := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  have hden : x ^ 2 * (x + 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1')
  rw [discreteDeriv_def, invSqMap_eq_inv_sq, invSqMap_eq_inv_sq, eval_quarticAuxPoly]
  have hmul : (((x + 1) ^ 2)⁻¹ - (x ^ 2)⁻¹ - b) * (x ^ 2 * (x + 1) ^ 2) =
      -(b * (x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * b⁻¹ * x + b⁻¹)) := by
    have h1 : ((x + 1) ^ 2)⁻¹ * (x + 1) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hx1')
    have h2 : (x ^ 2)⁻¹ * x ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hx0)
    have h3 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
    linear_combination x ^ 2 * h1 - (x + 1) ^ 2 * h2 + (2 * x + 1) * h3
  rw [← sub_eq_zero (a := ((x + 1) ^ 2)⁻¹ - (x ^ 2)⁻¹),
    ← mul_eq_zero_iff_right hden, hmul, neg_eq_zero, mul_eq_zero, or_iff_right hb0]

private lemma natCard_or_of_disjoint {α : Type*} [Finite α] {P Q : α → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    Nat.card {x : α // P x ∨ Q x} = Nat.card {x : α // P x} + Nat.card {x : α // Q x} := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun x ↦
        if hP : P x.1 then Sum.inl ⟨x.1, hP⟩ else Sum.inr ⟨x.1, x.2.resolve_left hP⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨x, hP⟩ | ⟨x, hQ⟩)
        · dsimp only; split_ifs with h
          · rfl
          · exact (h hP).elim
        · dsimp only; split_ifs with h
          · exact (hdisj x ⟨h, hQ⟩).elim
          · rfl }

/-- Over any field $F$, for $b \in F \setminus \{0, 1, -1\}$, the difference multiplicity
$\delta_{x \mapsto x^{-2}}(1, b)$ equals $T_b$ (`quarticAuxRootCount b`). -/
theorem diffEntry_invSqMap_one_of_ne {F : Type*} [Field F] {b : F}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    diffEntry (invSqMap : F → F) 1 b = quarticAuxRootCount b := by
  rw [diffEntry_def, quarticAuxRootCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [discreteDeriv_invSqMap_one_zero_val]
    exact ⟨fun h ↦ (hb1 h.symm).elim, fun h ↦ (eval_quarticAuxPoly_zero_ne_zero hb0 h).elim⟩
  rcases eq_or_ne x (-1) with rfl | hx1
  · rw [discreteDeriv_invSqMap_one_neg_one_val]
    exact ⟨fun h ↦ (hbm1 h.symm).elim, fun h ↦ (eval_quarticAuxPoly_neg_one_ne_zero hb0 h).elim⟩
  exact discreteDeriv_invSqMap_eq_iff_eval_quarticAuxPoly hx0 hx1 hb0

/-- Over any finite field $F$ of characteristic different from $2$,
$\delta_{x \mapsto x^{-2}}(1, 1) = 1 + T_1$. -/
theorem diffEntry_invSqMap_one_one {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    diffEntry (invSqMap : F → F) 1 1 = 1 + quarticAuxRootCount (1 : F) := by
  have hne : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hF
  have hiff (x : F) :
      discreteDeriv (invSqMap : F → F) 1 x = 1 ↔
        x = 0 ∨ (quarticAuxPoly (1 : F)).eval x = 0 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [discreteDeriv_invSqMap_one_zero_val, true_or]
    rcases eq_or_ne x (-1) with rfl | hx1
    · rw [discreteDeriv_invSqMap_one_neg_one_val]
      exact ⟨fun h ↦ (hne h).elim, fun h ↦
        (eval_quarticAuxPoly_neg_one_ne_zero one_ne_zero (h.resolve_left hx0)).elim⟩
    simp only [hx0, false_or]
    exact discreteDeriv_invSqMap_eq_iff_eval_quarticAuxPoly hx0 hx1 one_ne_zero
  rw [diffEntry_def, Nat.card_congr (Equiv.subtypeEquivRight hiff),
    natCard_or_of_disjoint
      (fun x ⟨hx0, hg⟩ ↦ eval_quarticAuxPoly_zero_ne_zero one_ne_zero (hx0 ▸ hg)),
    natCard_subtype_eq, quarticAuxRootCount_def]

/-- Over any finite field $F$ of characteristic different from $2$,
$\delta_{x \mapsto x^{-2}}(1, -1) = 1 + T_{-1}$. -/
theorem diffEntry_invSqMap_one_neg_one {F : Type*} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    diffEntry (invSqMap : F → F) 1 (-1) = 1 + quarticAuxRootCount (-1 : F) := by
  rw [diffEntry_invSqMap_one_neg, diffEntry_invSqMap_one_one hF, quarticAuxRootCount_neg]

/-- Over $\mathbb{F}_{p^n}$ with $p \ge 3$, $n > 0$, and $p^n > 3$,
$\delta_F(1, 0) = 1$. -/
theorem diffEntry_powerSubThree_one_zero {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    diffEntry (powerSubThree p n) 1 0 = 1 := by
  rw [powerSubThree_eq_invSqMap hn hp3]
  exact diffEntry_invSqMap_one_zero (by rw [ringChar.eq (GaloisField p n) p]; omega)

/-- Over $\mathbb{F}_{p^n}$ with $n > 0$ and $p^n > 3$, for $b \in \mathbb{F}_{p^n} \setminus
\{0, 1, -1\}$, $\delta_F(1, b) = T_b$. -/
theorem diffEntry_powerSubThree_one_of_ne {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hp3 : 3 < p ^ n)
    {b : GaloisField p n} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    diffEntry (powerSubThree p n) 1 b = quarticAuxRootCount b := by
  rw [powerSubThree_eq_invSqMap hn hp3]
  exact diffEntry_invSqMap_one_of_ne hb0 hb1 hbm1

/-- Over $\mathbb{F}_{p^n}$ with $p \ge 3$, $n > 0$, and $p^n > 3$,
$\delta_F(1, 1) = 1 + T_1$. -/
theorem diffEntry_powerSubThree_one_one {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    diffEntry (powerSubThree p n) 1 1 = 1 + quarticAuxRootCount (1 : GaloisField p n) := by
  rw [powerSubThree_eq_invSqMap hn hp3]
  exact diffEntry_invSqMap_one_one (by rw [ringChar.eq (GaloisField p n) p]; omega)

/-- Over $\mathbb{F}_{p^n}$ with $p \ge 3$, $n > 0$, and $p^n > 3$,
$\delta_F(1, -1) = 1 + T_{-1}$. -/
theorem diffEntry_powerSubThree_one_neg_one {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    diffEntry (powerSubThree p n) 1 (-1) = 1 + quarticAuxRootCount (-1 : GaloisField p n) := by
  rw [powerSubThree_eq_invSqMap hn hp3]
  exact diffEntry_invSqMap_one_neg_one (by rw [ringChar.eq (GaloisField p n) p]; omega)

/-- Boundary evaluation at $(p, n) = (3, 1)$: since $x^{3^1 - 3} = x^0 = 1$ is constant on
$\mathbb{F}_3$, $\delta_F(1, 0) = 3$. -/
theorem diffEntry_powerSubThree_three_one_zero :
    diffEntry (powerSubThree 3 1) 1 0 = 3 := by
  have hconst : powerSubThree 3 1 = fun _ ↦ (1 : GaloisField 3 1) := by
    funext x; rw [powerSubThree_def]; norm_num
  rw [diffEntry_def, hconst, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ by simp),
    GaloisField.card 3 1 one_ne_zero]
  norm_num

/-- Sharpness witness for $p^n > 3$ in `diffEntry_powerSubThree_one_zero`: at
$(p, n) = (3, 1)$, $\delta_F(1, 0) \neq 1$. -/
theorem diffEntry_powerSubThree_three_one_zero_ne_one :
    diffEntry (powerSubThree 3 1) 1 0 ≠ 1 := by
  rw [diffEntry_powerSubThree_three_one_zero]; decide

/-- Boundary evaluation at $(p, n) = (3, 1)$: $\delta_F(1, 1) = 0$ on $\mathbb{F}_3$. -/
theorem diffEntry_powerSubThree_three_one_one :
    diffEntry (powerSubThree 3 1) 1 1 = 0 := by
  have hconst : powerSubThree 3 1 = fun _ ↦ (1 : GaloisField 3 1) := by
    funext x; rw [powerSubThree_def]; norm_num
  rw [diffEntry_def, hconst]
  have : IsEmpty {x : GaloisField 3 1 //
      discreteDeriv (fun _ : GaloisField 3 1 ↦ 1) 1 x = 1} :=
    ⟨fun ⟨x, hx⟩ ↦ by simp at hx⟩
  exact Nat.card_of_isEmpty

/-- Sharpness witness for $p^n > 3$ in `diffEntry_powerSubThree_one_one`: at
$(p, n) = (3, 1)$, $\delta_F(1, 1) \neq 1 + T_1$. -/
theorem diffEntry_powerSubThree_three_one_one_ne :
    diffEntry (powerSubThree 3 1) 1 1 ≠ 1 + quarticAuxRootCount (1 : GaloisField 3 1) := by
  rw [diffEntry_powerSubThree_three_one_one]; omega

end DerivativeReduction

/-! ### 3. Exact Five-Branch Evaluation of $T_1$ -/

section RootCountOne

private lemma natCard_monic_quadratic_eq_zero {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (c₁ c₀ : F) :
    (Nat.card {x : F // x ^ 2 + c₁ * x + c₀ = 0} : ℤ) =
      quadChar F (c₁ ^ 2 - 4 * c₀) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let aff : F ≃ F := (Equiv.mulLeft₀ 2 h2).trans (Equiv.addRight c₁)
  have hiff (x : F) : x ^ 2 + c₁ * x + c₀ = 0 ↔ (aff x) ^ 2 = c₁ ^ 2 - 4 * c₀ := by
    have hid : (aff x) ^ 2 - (c₁ ^ 2 - 4 * c₀) = 4 * (x ^ 2 + c₁ * x + c₀) := by
      change (2 * x + c₁) ^ 2 - (c₁ ^ 2 - 4 * c₀) = 4 * (x ^ 2 + c₁ * x + c₀)
      ring
    rw [← sub_eq_zero (a := (aff x) ^ 2), hid, mul_eq_zero, or_iff_right h4]
  have hcongr :
      {x : F // x ^ 2 + c₁ * x + c₀ = 0} ≃ {y : F // y ^ 2 = c₁ ^ 2 - 4 * c₀} :=
    (Equiv.subtypeEquivRight hiff).trans (aff.subtypeEquiv fun _ ↦ Iff.rfl)
  rw [Nat.card_congr hcongr]
  exact natCard_sq_eq_eq_quadChar_add_one hF (c₁ ^ 2 - 4 * c₀)

private lemma ringChar_ne_two_of_quadChar_two_eq_one {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) :
    ringChar F ≠ 2 := by
  intro hc
  have h2_zero : (2 : F) = 0 := by
    have : CharP F 2 := hc ▸ ringChar.charP F
    exact CharP.cast_eq_zero F 2
  rw [h2_zero, quadChar_zero] at h2
  exact zero_ne_one h2

private lemma quarticAuxRootCount_one_cast_of_sq_eq_two {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {s : F} (hs : s ^ 2 = 2) :
    (quarticAuxRootCount (1 : F) : ℤ) =
      2 + quadChar F (-1 + 2 * s) + quadChar F (-1 - 2 * s) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hs0 : s ≠ 0 := fun h ↦ h2 (by rw [← hs, h, sq, mul_zero])
  have hfac (x : F) :
      (quarticAuxPoly (1 : F)).eval x = 0 ↔
        x ^ 2 + (1 + s) * x + 1 = 0 ∨ x ^ 2 + (1 - s) * x + 1 = 0 := by
    rw [eval_quarticAuxPoly, inv_one, mul_one,
      show x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1 =
        (x ^ 2 + (1 + s) * x + 1) * (x ^ 2 + (1 - s) * x + 1) by
        linear_combination x ^ 2 * hs,
      mul_eq_zero]
  have hdisj (x : F) : ¬ (x ^ 2 + (1 + s) * x + 1 = 0 ∧ x ^ 2 + (1 - s) * x + 1 = 0) := by
    rintro ⟨hp, hm⟩
    have hdiff : 2 * s * x = 0 := by linear_combination hp - hm
    have hx0 : x = 0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hs0)
    rw [hx0] at hp
    exact one_ne_zero (by linear_combination hp)
  rw [quarticAuxRootCount_def, Nat.card_congr (Equiv.subtypeEquivRight hfac),
    natCard_or_of_disjoint hdisj, Nat.cast_add, natCard_monic_quadratic_eq_zero hF,
    natCard_monic_quadratic_eq_zero hF,
    show (1 + s) ^ 2 - 4 * (1 : F) = -1 + 2 * s by linear_combination hs,
    show (1 - s) ^ 2 - 4 * (1 : F) = -1 - 2 * s by linear_combination hs]
  ring

/-- When $\eta(-7) = 1$ in a finite field $F$ and $s \in F$ satisfies $s^2 = 2$, the two conjugate
factors $-1 + 2 s$ and $-1 - 2 s$ of $-7$ have the same quadratic character value. -/
theorem quadChar_neg_one_add_two_mul_eq_sub {F : Type*} [Field F] [Finite F]
    (h7 : quadChar F (-7) = 1) {s : F} (hs : s ^ 2 = 2) :
    quadChar F (-1 + 2 * s) = quadChar F (-1 - 2 * s) := by
  have hprod : (-1 + 2 * s) * (-1 - 2 * s) = -7 := by linear_combination -4 * hs
  have h7_ne : (-7 : F) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [h7]; decide)
  have hsub_ne : -1 - 2 * s ≠ 0 := right_ne_zero_of_mul (hprod ▸ h7_ne)
  have hmul : quadChar F (-1 + 2 * s) * quadChar F (-1 - 2 * s) = 1 := by
    rw [← map_mul, hprod, h7]
  calc
    quadChar F (-1 + 2 * s) =
        (quadChar F (-1 + 2 * s) * quadChar F (-1 - 2 * s)) * quadChar F (-1 - 2 * s) := by
      rw [mul_assoc, ← sq, quadChar_sq_one hsub_ne, mul_one]
    _ = quadChar F (-1 - 2 * s) := by rw [hmul, one_mul]

/-- Choice-independence of the square root $s^2 = 2$: when $\eta(2) = 1$ and $\eta(-7) = 1$ in $F$,
$\eta(-1 + 2 s) = 1$ holds for *some* $s$ with $s^2 = 2$ if and only if it holds for *every* $s$
with $s^2 = 2$. -/
theorem exists_sq_eq_two_quadChar_eq_one_iff_forall {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = 1) :
    (∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = 1) ↔
      ∀ s : F, s ^ 2 = 2 → quadChar F (-1 + 2 * s) = 1 := by
  constructor
  · rintro ⟨s₀, hs₀, hq₀⟩ s hs
    have hfac : (s - s₀) * (s + s₀) = 0 := by linear_combination hs - hs₀
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · rw [sub_eq_zero.mp hsub]; exact hq₀
    · rw [eq_neg_of_add_eq_zero_left hadd, show -1 + 2 * -s₀ = -1 - 2 * s₀ by ring,
        ← quadChar_neg_one_add_two_mul_eq_sub h7 hs₀]
      exact hq₀
  · intro hall
    have h2_ne : (2 : F) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [h2]; decide)
    obtain ⟨s₀, hs₀⟩ := (quadChar_one_iff_isSquare h2_ne).mp h2
    have hs₀_sq : s₀ ^ 2 = 2 := by rw [sq, ← hs₀]
    exact ⟨s₀, hs₀_sq, hall s₀ hs₀_sq⟩

/-- Dichotomy for $\eta(-1 + 2\sqrt{2})$ when $\eta(2) = 1$ and $\eta(-7) = 1$: the negation of
$\exists s, s^2 = 2 \wedge \eta(-1 + 2 s) = 1$ is equivalent to
$\exists s, s^2 = 2 \wedge \eta(-1 + 2 s) = -1$. -/
theorem not_exists_sq_eq_two_quadChar_eq_one_iff {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = 1) :
    ¬ (∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = 1) ↔
      ∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = -1 := by
  constructor
  · intro hnot
    have h2_ne : (2 : F) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [h2]; decide)
    obtain ⟨s₀, hs₀⟩ := (quadChar_one_iff_isSquare h2_ne).mp h2
    have hs₀_sq : s₀ ^ 2 = 2 := by rw [sq, ← hs₀]
    have hprod : (-1 + 2 * s₀) * (-1 - 2 * s₀) = -7 := by linear_combination -4 * hs₀_sq
    have h7_ne : (-7 : F) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [h7]; decide)
    have hadd_ne : -1 + 2 * s₀ ≠ 0 := left_ne_zero_of_mul (hprod ▸ h7_ne)
    rcases quadChar_dichotomy hadd_ne with hpos | hneg
    · exact (hnot ⟨s₀, hs₀_sq, hpos⟩).elim
    · exact ⟨s₀, hs₀_sq, hneg⟩
  · rintro ⟨s₁, hs₁, hneg⟩ hex
    have hpos := (exists_sq_eq_two_quadChar_eq_one_iff_forall h2 h7).mp hex s₁ hs₁
    omega

/-- When $\eta(2) = -1$ in a finite field $F$, `quarticAuxPoly (1 : F)` has no roots in $F$
($T_1 = 0$). -/
theorem quarticAuxRootCount_one_of_quadChar_two_neg_one {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = -1) :
    quarticAuxRootCount (1 : F) = 0 := by
  rw [quarticAuxRootCount_def]
  have : IsEmpty {x : F // (quarticAuxPoly (1 : F)).eval x = 0} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hx0 : x ≠ 0 := fun h ↦ eval_quarticAuxPoly_zero_ne_zero one_ne_zero (h ▸ hx)
    rw [eval_quarticAuxPoly, inv_one, mul_one] at hx
    have hsq : ((x ^ 2 + x + 1) / x) ^ 2 = 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hx0)]
      linear_combination hx
    exact (quadChar_neg_one_iff_not_isSquare.mp h2) ⟨(x ^ 2 + x + 1) / x, by rw [← sq, hsq]⟩
  exact Nat.card_of_isEmpty

/-- When $\eta(2) = \eta(-7) = 1$ in $F$ and $\eta(-1 + 2 s) = -1$ for a square root $s^2 = 2$,
`quarticAuxPoly (1 : F)` has no roots in $F$ ($T_1 = 0$). -/
theorem quarticAuxRootCount_one_of_quadChar_split_neg_one {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = 1)
    (hs : ∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = -1) :
    quarticAuxRootCount (1 : F) = 0 := by
  obtain ⟨s, hs_sq, hqs⟩ := hs
  have hcast := quarticAuxRootCount_one_cast_of_sq_eq_two
    (ringChar_ne_two_of_quadChar_two_eq_one h2) hs_sq
  rw [← quadChar_neg_one_add_two_mul_eq_sub h7 hs_sq, hqs] at hcast
  omega

private lemma quarticAuxRootCount_one_seven_cast {n : ℕ} (hn : n ≠ 0) :
    (quarticAuxRootCount (1 : GaloisField 7 n) : ℤ) = 2 + (-1 : ℤ) ^ n := by
  have hF : ringChar (GaloisField 7 n) ≠ 2 := by rw [ringChar.eq (GaloisField 7 n) 7]; decide
  have h7 : (7 : GaloisField 7 n) = 0 := CharP.cast_eq_zero (GaloisField 7 n) 7
  have hs : (3 : GaloisField 7 n) ^ 2 = 2 := by linear_combination h7
  have hcast := quarticAuxRootCount_one_cast_of_sq_eq_two hF hs
  have hsub : (-1 - 2 * (3 : GaloisField 7 n)) = 0 := by linear_combination -h7
  have hadd : (-1 + 2 * (3 : GaloisField 7 n)) = ((5 : ℕ) : GaloisField 7 n) := by norm_num
  have hq5_zmod : quadChar (ZMod 7) 5 = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]
    rintro ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide
  have hq5 : quadChar (GaloisField 7 n) ((5 : ℕ) : GaloisField 7 n) = (-1 : ℤ) ^ n := by
    have hc := quadChar_natCast_galoisField 7 n (by decide) hn 5
    simpa only [Nat.cast_ofNat, hq5_zmod] using hc
  rw [hsub, quadChar_zero, hadd, hq5] at hcast
  omega

/-- Over $\mathbb{F}_{7^n}$ with $n$ odd, `quarticAuxPoly (1 : GaloisField 7 n)` has $T_1 = 1$
root in $\mathbb{F}_{7^n}$. -/
theorem quarticAuxRootCount_one_seven_of_odd {n : ℕ} (hn : Odd n) :
    quarticAuxRootCount (1 : GaloisField 7 n) = 1 := by
  have hcast := quarticAuxRootCount_one_seven_cast (n := n) (by rcases hn with ⟨k, rfl⟩; omega)
  rw [hn.neg_one_pow] at hcast; omega

/-- Over $\mathbb{F}_{7^n}$ with $n > 0$ even, `quarticAuxPoly (1 : GaloisField 7 n)` has
$T_1 = 3$ distinct roots in $\mathbb{F}_{7^n}$. -/
theorem quarticAuxRootCount_one_seven_of_even {n : ℕ} (hn0 : 0 < n) (hn : Even n) :
    quarticAuxRootCount (1 : GaloisField 7 n) = 3 := by
  have hcast := quarticAuxRootCount_one_seven_cast hn0.ne'
  rw [hn.neg_one_pow] at hcast; omega

/-- When $\eta(2) = 1$ and $\eta(-7) = -1$ in $F$, `quarticAuxPoly (1 : F)` has $T_1 = 2$ distinct
roots in $F$. -/
theorem quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = -1) :
    quarticAuxRootCount (1 : F) = 2 := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_quadChar_two_eq_one h2
  obtain ⟨s, hs⟩ := (quadChar_one_iff_isSquare (Ring.two_ne_zero hF)).mp h2
  have hs_sq : s ^ 2 = 2 := by rw [sq, ← hs]
  have hcast := quarticAuxRootCount_one_cast_of_sq_eq_two hF hs_sq
  have hprod : (-1 + 2 * s) * (-1 - 2 * s) = -7 := by linear_combination -4 * hs_sq
  have h7_ne : (-7 : F) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [h7]; decide)
  have hmul : quadChar F (-1 + 2 * s) * quadChar F (-1 - 2 * s) = -1 := by
    rw [← map_mul, hprod, h7]
  rcases quadChar_dichotomy (left_ne_zero_of_mul (hprod ▸ h7_ne)) with h1 | h1 <;>
    rcases quadChar_dichotomy (right_ne_zero_of_mul (hprod ▸ h7_ne)) with h2' | h2' <;>
    rw [h1, h2'] at hmul hcast <;> omega

/-- When $\eta(2) = \eta(-7) = 1$ in $F$ and $\eta(-1 + 2 s) = 1$ for a square root $s^2 = 2$,
`quarticAuxPoly (1 : F)` splits into $T_1 = 4$ distinct roots in $F$. -/
theorem quarticAuxRootCount_one_of_quadChar_split_one {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = 1)
    (hs : ∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = 1) :
    quarticAuxRootCount (1 : F) = 4 := by
  obtain ⟨s, hs_sq, hqs⟩ := hs
  have hcast := quarticAuxRootCount_one_cast_of_sq_eq_two
    (ringChar_ne_two_of_quadChar_two_eq_one h2) hs_sq
  rw [← quadChar_neg_one_add_two_mul_eq_sub h7 hs_sq, hqs] at hcast
  omega

private lemma neg_seven_ne_zero_of_ne_seven {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] (hp7 : p ≠ 7) :
    (-7 : F) ≠ 0 := by
  rw [neg_ne_zero, show (7 : F) = ((7 : ℕ) : F) by norm_num, Ne, CharP.cast_eq_zero_iff F p 7]
  intro hdvd
  rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hdvd with h1 | h7
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hp7 h7

/-- Complete five-branch evaluation of $T_1$ (`quarticAuxRootCount (1 : GaloisField p n)`) for
every odd prime $p \ge 3$ and $n > 0$ (including $(p, n) = (3, 1)$). -/
theorem quarticAuxRootCount_one {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    quarticAuxRootCount (1 : GaloisField p n) =
      if p = 7 ∧ Odd n then 1
      else if p = 7 ∧ Even n then 3
      else if quadChar (GaloisField p n) 2 = -1 then 0
      else if quadChar (GaloisField p n) (-7) = -1 then 2
      else @ite _ (∃ s : GaloisField p n,
        s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1)
        (Classical.propDecidable _) 4 0 := by
  rcases eq_or_ne p 7 with rfl | hp7
  · by_cases hodd : Odd n
    · simp only [true_and, hodd, ↓reduceIte]
      exact quarticAuxRootCount_one_seven_of_odd hodd
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      simp only [true_and, hodd, heven, ↓reduceIte]
      exact quarticAuxRootCount_one_seven_of_even hn heven
  · simp only [hp7, false_and, ↓reduceIte]
    have h2_ne : (2 : GaloisField p n) ≠ 0 :=
      Ring.two_ne_zero (by rw [ringChar.eq (GaloisField p n) p]; omega)
    rcases quadChar_dichotomy h2_ne with h2_pos | h2_neg
    · simp only [show quadChar (GaloisField p n) 2 ≠ -1 by rw [h2_pos]; decide, ↓reduceIte]
      rcases quadChar_dichotomy
          (neg_seven_ne_zero_of_ne_seven (F := GaloisField p n) hp7) with h7_pos | h7_neg
      · simp only [show quadChar (GaloisField p n) (-7) ≠ -1 by rw [h7_pos]; decide, ↓reduceIte]
        split_ifs with hsplit
        · exact quarticAuxRootCount_one_of_quadChar_split_one h2_pos h7_pos hsplit
        · exact quarticAuxRootCount_one_of_quadChar_split_neg_one h2_pos h7_pos
            ((not_exists_sq_eq_two_quadChar_eq_one_iff h2_pos h7_pos).mp hsplit)
      · simp only [h7_neg, ↓reduceIte]
        exact quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2_pos h7_neg
    · simp only [h2_neg, ↓reduceIte]
      exact quarticAuxRootCount_one_of_quadChar_two_neg_one h2_neg

private lemma quarticAuxRootCount_one_exhaust {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (quadChar (GaloisField p n) 2 = -1 ∨
      (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = -1)) ∨
    (p = 7 ∧ Odd n) ∨
    (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1) ∨
    (p = 7 ∧ Even n) ∨
    (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
      ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1) := by
  rcases eq_or_ne p 7 with rfl | hp7
  · by_cases hodd : Odd n
    · exact Or.inr (Or.inl ⟨rfl, hodd⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.not_odd_iff_even.mp hodd⟩)))
  · have h2_ne : (2 : GaloisField p n) ≠ 0 :=
      Ring.two_ne_zero (by rw [ringChar.eq (GaloisField p n) p]; omega)
    rcases quadChar_dichotomy h2_ne with h2 | h2
    · rcases quadChar_dichotomy
          (neg_seven_ne_zero_of_ne_seven (F := GaloisField p n) hp7) with h7 | h7
      · by_cases hs : ∃ s : GaloisField p n,
            s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h7, hs⟩)))
        · exact Or.inl (Or.inr ⟨h2, h7,
            (not_exists_sq_eq_two_quadChar_eq_one_iff h2 h7).mp hs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h7⟩))
    · exact Or.inl (Or.inl h2)

private lemma quarticAuxRootCount_one_of_zero_cond {p n : ℕ}
    [Fact p.Prime]
    (h0 : quadChar (GaloisField p n) 2 = -1 ∨
      (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = -1)) :
    quarticAuxRootCount (1 : GaloisField p n) = 0 := by
  rcases h0 with h2 | ⟨h2, h7, hs⟩
  · exact quarticAuxRootCount_one_of_quadChar_two_neg_one h2
  · exact quarticAuxRootCount_one_of_quadChar_split_neg_one h2 h7 hs

/-- Exact characterization of $T_1 = 4$ over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem quarticAuxRootCount_one_eq_four_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    quarticAuxRootCount (1 : GaloisField p n) = 4 ↔
      quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1 := by
  refine ⟨fun hT ↦ ?_, fun ⟨h2, h7, hs⟩ ↦ quarticAuxRootCount_one_of_quadChar_split_one h2 h7 hs⟩
  rcases quarticAuxRootCount_one_exhaust (n := n) hp with
    h0 | ⟨rfl, hodd⟩ | ⟨h2, h7⟩ | ⟨rfl, hev⟩ | h4
  · rw [quarticAuxRootCount_one_of_zero_cond h0] at hT; omega
  · rw [quarticAuxRootCount_one_seven_of_odd hodd] at hT; omega
  · rw [quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 h7] at hT; omega
  · rw [quarticAuxRootCount_one_seven_of_even hn hev] at hT; omega
  · exact h4

/-- Exact characterization of $T_1 = 3$ over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem quarticAuxRootCount_one_eq_three_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    quarticAuxRootCount (1 : GaloisField p n) = 3 ↔ p = 7 ∧ Even n := by
  refine ⟨fun hT ↦ ?_, fun ⟨hp7, hev⟩ ↦ hp7 ▸ quarticAuxRootCount_one_seven_of_even hn hev⟩
  rcases quarticAuxRootCount_one_exhaust (n := n) hp with
    h0 | ⟨rfl, hodd⟩ | ⟨h2, h7⟩ | h3 | ⟨h2, h7, hs⟩
  · rw [quarticAuxRootCount_one_of_zero_cond h0] at hT; omega
  · rw [quarticAuxRootCount_one_seven_of_odd hodd] at hT; omega
  · rw [quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 h7] at hT; omega
  · exact h3
  · rw [quarticAuxRootCount_one_of_quadChar_split_one h2 h7 hs] at hT; omega

/-- Exact characterization of $T_1 = 2$ over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem quarticAuxRootCount_one_eq_two_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    quarticAuxRootCount (1 : GaloisField p n) = 2 ↔
      quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 := by
  refine ⟨fun hT ↦ ?_, fun ⟨h2, h7⟩ ↦ quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 h7⟩
  rcases quarticAuxRootCount_one_exhaust (n := n) hp with
    h0 | ⟨rfl, hodd⟩ | h2 | ⟨rfl, hev⟩ | ⟨h2, h7, hs⟩
  · rw [quarticAuxRootCount_one_of_zero_cond h0] at hT; omega
  · rw [quarticAuxRootCount_one_seven_of_odd hodd] at hT; omega
  · exact h2
  · rw [quarticAuxRootCount_one_seven_of_even hn hev] at hT; omega
  · rw [quarticAuxRootCount_one_of_quadChar_split_one h2 h7 hs] at hT; omega

/-- Exact characterization of $T_1 = 1$ over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem quarticAuxRootCount_one_eq_one_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    quarticAuxRootCount (1 : GaloisField p n) = 1 ↔ p = 7 ∧ Odd n := by
  refine ⟨fun hT ↦ ?_, fun ⟨hp7, hodd⟩ ↦ hp7 ▸ quarticAuxRootCount_one_seven_of_odd hodd⟩
  rcases quarticAuxRootCount_one_exhaust (n := n) hp with
    h0 | h1 | ⟨h2, h7⟩ | ⟨rfl, hev⟩ | ⟨h2, h7, hs⟩
  · rw [quarticAuxRootCount_one_of_zero_cond h0] at hT; omega
  · exact h1
  · rw [quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 h7] at hT; omega
  · rw [quarticAuxRootCount_one_seven_of_even hn hev] at hT; omega
  · rw [quarticAuxRootCount_one_of_quadChar_split_one h2 h7 hs] at hT; omega

/-- Exact characterization of $T_1 = 0$ over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem quarticAuxRootCount_one_eq_zero_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    quarticAuxRootCount (1 : GaloisField p n) = 0 ↔
      quadChar (GaloisField p n) 2 = -1 ∨
        (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
          ∃ s : GaloisField p n,
            s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = -1) := by
  refine ⟨fun hT ↦ ?_, quarticAuxRootCount_one_of_zero_cond⟩
  rcases quarticAuxRootCount_one_exhaust (n := n) hp with
    h0 | ⟨rfl, hodd⟩ | ⟨h2, h7⟩ | ⟨rfl, hev⟩ | ⟨h2, h7, hs⟩
  · exact h0
  · rw [quarticAuxRootCount_one_seven_of_odd hodd] at hT; omega
  · rw [quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 h7] at hT; omega
  · rw [quarticAuxRootCount_one_seven_of_even hn hev] at hT; omega
  · rw [quarticAuxRootCount_one_of_quadChar_split_one h2 h7 hs] at hT; omega

end RootCountOne

/-! ### 4. Quartic and Base-Field Parity Criteria for $\eta(-1 + 2\sqrt{2}) = 1$ -/

section SplitCriteria

/-- Over any finite field $F$ of characteristic different from $2$ and $7$, there exists a square
root $s \in F$ of $2$ with $\eta(-1 + 2 s) = 1$ if and only if $X^4 + 2 X^2 - 7$ has a root in
$F$. -/
theorem exists_sq_eq_two_quadChar_eq_one_iff_quartic {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) (hF7 : ringChar F ≠ 7) :
    (∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = 1) ↔
      ∃ x : F, x ^ 4 + 2 * x ^ 2 - 7 = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h7 : (7 : F) ≠ 0 := by
    intro hc
    have hdvd : ringChar F ∣ 7 := (ringChar.spec F 7).mp (by norm_cast)
    rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd with h1 | h7eq
    · exact CharP.char_ne_one F (ringChar F) h1
    · exact hF7 h7eq
  constructor
  · rintro ⟨s, hs, hq⟩
    have hne : -1 + 2 * s ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [hq]; decide)
    obtain ⟨x, hx⟩ := (quadChar_one_iff_isSquare hne).mp hq
    have hx_sq : x ^ 2 = -1 + 2 * s := by rw [sq, ← hx]
    exact ⟨x, by linear_combination (x ^ 2 + 1 + 2 * s) * hx_sq + 4 * hs⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h ↦ h7 (by rw [h] at hx; linear_combination -hx)
    refine ⟨(x ^ 2 + 1) / 2, ?_, ?_⟩
    · rw [div_pow, div_eq_iff (pow_ne_zero 2 h2)]
      linear_combination hx
    · rw [mul_div_cancel₀ _ h2, show -1 + (x ^ 2 + 1) = x ^ 2 by ring]
      exact quadChar_sq_one' hx0

/-- Corollary of `exists_sq_eq_two_quadChar_eq_one_iff_quartic` when $\eta(-7) = 1$
(which automatically excludes characteristic $7$). -/
theorem exists_sq_eq_two_quadChar_eq_one_iff_quartic_of_quadChar_neg_seven {F : Type*} [Field F]
    [Finite F] (hF2 : ringChar F ≠ 2) (h7 : quadChar F (-7) = 1) :
    (∃ s : F, s ^ 2 = 2 ∧ quadChar F (-1 + 2 * s) = 1) ↔
      ∃ x : F, x ^ 4 + 2 * x ^ 2 - 7 = 0 := by
  refine exists_sq_eq_two_quadChar_eq_one_iff_quartic hF2 fun hc ↦ ?_
  have h7_zero : (7 : F) = 0 := by
    have : CharP F 7 := hc ▸ ringChar.charP F
    exact CharP.cast_eq_zero F 7
  rw [h7_zero, neg_zero, quadChar_zero] at h7
  exact zero_ne_one h7

private lemma unit_pow_eq_one_iff {u : ℤ} (hu : u ^ 2 = 1) (n : ℕ) :
    u ^ n = 1 ↔ u = 1 ∨ Even n := by
  rcases sq_eq_one_iff.mp hu with rfl | rfl
  · simp
  · by_cases heven : Even n
    · simp [heven, heven.neg_one_pow]
    · simp [heven, (Nat.not_even_iff_odd.mp heven).neg_one_pow]

/-- Base-field parity criterion when $(\frac{2}{p}) = 1$: over $\mathbb{F}_{p^n}$ ($p \ge 3$,
$n > 0$) with $\eta(2) = \eta(-7) = 1$, $\eta(-1 + 2\sqrt{2}) = 1$ holds in $\mathbb{F}_{p^n}$ if
and only if it already holds in $\mathbb{F}_p$ or $n$ is even. -/
theorem exists_sq_eq_two_quadChar_galoisField_of_zmod_one {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (h2 : quadChar (GaloisField p n) 2 = 1)
    (h7 : quadChar (GaloisField p n) (-7) = 1) (h2p : quadChar (ZMod p) 2 = 1) :
    (∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1) ↔
      (∃ s₀ : ZMod p, s₀ ^ 2 = 2 ∧ quadChar (ZMod p) (-1 + 2 * s₀) = 1) ∨ Even n := by
  have hp2 : p ≠ 2 := by omega
  have h2z_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨s₀, hs₀⟩ := (quadChar_one_iff_isSquare h2z_ne).mp h2p
  have hs₀_sq : s₀ ^ 2 = 2 := by rw [sq, ← hs₀]
  let ι := algebraMap (ZMod p) (GaloisField p n)
  have hι_sq : (ι s₀) ^ 2 = 2 := by rw [← map_pow, hs₀_sq, map_ofNat]
  have hp7 : p ≠ 7 := fun h ↦ by
    subst h
    have h0 : (-7 : GaloisField 7 n) = 0 := by
      rw [neg_eq_zero]; exact CharP.cast_eq_zero (GaloisField 7 n) 7
    rw [h0, quadChar_zero] at h7; exact zero_ne_one h7
  have hprod₀ : (-1 + 2 * s₀) * (-1 - 2 * s₀) = -7 := by linear_combination -4 * hs₀_sq
  have h7z_ne : (-7 : ZMod p) ≠ 0 := neg_seven_ne_zero_of_ne_seven hp7
  have hadd₀_ne : -1 + 2 * s₀ ≠ 0 := left_ne_zero_of_mul (hprod₀ ▸ h7z_ne)
  have hlhs :
      (∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1) ↔
        quadChar (ZMod p) (-1 + 2 * s₀) = 1 ∨ Even n := by
    rw [exists_sq_eq_two_quadChar_eq_one_iff_forall h2 h7]
    refine ⟨fun hall ↦ ?_, fun hor s hs ↦ ?_⟩
    · have hval := hall (ι s₀) hι_sq
      rw [show -1 + 2 * ι s₀ = ι (-1 + 2 * s₀) by simp [ι, map_ofNat],
        quadChar_algebraMap_galoisField p n hp2 hn.ne'] at hval
      exact (unit_pow_eq_one_iff (quadChar_sq_one hadd₀_ne) n).mp hval
    · have hval : quadChar (GaloisField p n) (-1 + 2 * ι s₀) = 1 := by
        rw [show -1 + 2 * ι s₀ = ι (-1 + 2 * s₀) by simp [ι, map_ofNat],
          quadChar_algebraMap_galoisField p n hp2 hn.ne']
        exact (unit_pow_eq_one_iff (quadChar_sq_one hadd₀_ne) n).mpr hor
      exact (exists_sq_eq_two_quadChar_eq_one_iff_forall h2 h7).mp ⟨ι s₀, hι_sq, hval⟩ s hs
  rw [hlhs]
  by_cases heven : Even n
  · simp [heven]
  · simp only [heven, or_false]
    have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have h7z : quadChar (ZMod p) (-7) = 1 := by
      have hc := quadChar_intCast_galoisField p n hp2 hn.ne' (-7)
      simp only [Int.cast_neg, Int.cast_ofNat] at hc
      rw [h7] at hc
      rcases quadChar_dichotomy h7z_ne with hpos | hneg
      · exact hpos
      · rw [hneg, hodd.neg_one_pow] at hc; omega
    exact ⟨fun hq₀ ↦ ⟨s₀, hs₀_sq, hq₀⟩,
      fun hex ↦ (exists_sq_eq_two_quadChar_eq_one_iff_forall h2p h7z).mp hex s₀ hs₀_sq⟩

/-- When $(\frac{2}{p}) = -1$ and $\eta_{\mathbb{F}_{p^n}}(2) = 1$ ($p \ge 3$, $n > 0$), the
extension degree $n$ is necessarily even. -/
theorem even_of_quadChar_two_galoisField_of_zmod_neg_one {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (h2 : quadChar (GaloisField p n) 2 = 1) (h2p : quadChar (ZMod p) 2 = -1) :
    Even n := by
  have hc := quadChar_natCast_galoisField p n (by omega) hn.ne' 2
  simp only [Nat.cast_ofNat] at hc
  rw [h2, h2p] at hc
  by_contra hnot
  rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at hc
  omega

private lemma geom_sum_sq_mod_two_of_odd {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ j ∈ Finset.range k, (p ^ 2) ^ j) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp hp.pow.pow]
    omega

private lemma pow_even_div_two_decomp {p : ℕ} (hp : Odd p) (k : ℕ) :
    p ^ (2 * k) / 2 = (p + 1) * ((p / 2) * ∑ j ∈ Finset.range k, (p ^ 2) ^ j) := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨t, rfl⟩; omega
  have hp_sq1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp1
  have hp_div : 2 * (p / 2) = p - 1 := by rcases hp with ⟨t, rfl⟩; omega
  have hgeom : (p ^ 2 - 1) * ∑ j ∈ Finset.range k, (p ^ 2) ^ j = (p ^ 2) ^ k - 1 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hm1 : 1 ≤ (p ^ 2) ^ m := Nat.one_le_pow m (p ^ 2) hp_sq1
      have hm2 : 1 ≤ (p ^ 2) ^ (m + 1) := Nat.one_le_pow (m + 1) (p ^ 2) hp_sq1
      zify [hp_sq1, hm1, hm2]; ring
  have hp2k_div : 2 * (p ^ (2 * k) / 2) = p ^ (2 * k) - 1 := by
    rcases hp.pow (n := 2 * k) with ⟨t, ht⟩; omega
  have hp_sq_sub : p ^ 2 - 1 = 2 * ((p + 1) * (p / 2)) := by
    have h1 : (p + 1) * (p - 1) = p ^ 2 - 1 := by zify [hp1, hp_sq1]; ring
    rw [← h1, ← hp_div]; ring
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  calc
    2 * (p ^ (2 * k) / 2) = (p ^ 2) ^ k - 1 := by rw [hp2k_div, pow_mul]
    _ = (p ^ 2 - 1) * ∑ j ∈ Finset.range k, (p ^ 2) ^ j := hgeom.symm
    _ = 2 * ((p + 1) * ((p / 2) * ∑ j ∈ Finset.range k, (p ^ 2) ^ j)) := by
        rw [hp_sq_sub]; ring

private lemma quadChar_split_galoisField_two_mul {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hk : 0 < k) (h2p : quadChar (ZMod p) 2 = -1) (hp7 : p ≠ 7)
    {s : GaloisField p (2 * k)} (hs : s ^ 2 = 2) :
    quadChar (GaloisField p (2 * k)) (-1 + 2 * s) = quadChar (ZMod p) (-7) ^ k := by
  have hp2 : p ≠ 2 := by omega
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hcharZ : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hcharE : ringChar (GaloisField p (2 * k)) ≠ 2 := by
    rw [ringChar.eq (GaloisField p (2 * k)) p]; exact hp2
  let ι := algebraMap (ZMod p) (GaloisField p (2 * k))
  have h2_pow_zmod : (2 : ZMod p) ^ (p / 2) = -1 := by
    have heul := quadChar_eq_pow_of_char_ne_two' hcharZ (2 : ZMod p)
    rw [h2p, Nat.card_zmod, Int.cast_neg, Int.cast_one] at heul
    exact heul.symm
  have h2_pow : (2 : GaloisField p (2 * k)) ^ (p / 2) = -1 := by
    simpa only [ι, map_pow, map_ofNat, map_neg, map_one] using congrArg ι h2_pow_zmod
  have hsp : s ^ p = -s := by
    have hp_eq : p = 2 * (p / 2) + 1 := by rcases hodd_p with ⟨t, rfl⟩; omega
    have hpow (m : ℕ) (hm : m = 2 * (p / 2) + 1) : s ^ m = (s ^ 2) ^ (p / 2) * s := by
      rw [hm, pow_add, pow_mul, pow_one]
    rw [hpow p hp_eq, hs, h2_pow, neg_one_mul]
  have h2p_frob : (2 : GaloisField p (2 * k)) ^ p = 2 := by
    simpa only [ι, map_pow, map_ofNat] using congrArg ι (ZMod.pow_card (2 : ZMod p))
  have hnorm : (-1 + 2 * s) ^ (p + 1) = -7 := by
    have hfrob : (-1 + 2 * s) ^ p = -1 - 2 * s := by
      rw [add_pow_char, mul_pow, hodd_p.neg_one_pow, h2p_frob, hsp]; ring
    rw [pow_add, pow_one, hfrob]; linear_combination -4 * hs
  set S := ∑ j ∈ Finset.range k, (p ^ 2) ^ j
  have h7z_eul : (-7 : ZMod p) ^ (p / 2) = (quadChar (ZMod p) (-7) : ZMod p) := by
    have heul := quadChar_eq_pow_of_char_ne_two' hcharZ (-7 : ZMod p)
    rw [Nat.card_zmod] at heul
    exact heul.symm
  have h7_pow : (-7 : GaloisField p (2 * k)) ^ (p / 2) =
      ((quadChar (ZMod p) (-7) : ℤ) : GaloisField p (2 * k)) := by
    simpa only [ι, map_pow, map_neg, map_ofNat, map_intCast] using congrArg ι h7z_eul
  have h7z_sq : quadChar (ZMod p) (-7) ^ 2 = 1 :=
    quadChar_sq_one (neg_seven_ne_zero_of_ne_seven (F := ZMod p) hp7)
  have hS_pow : quadChar (ZMod p) (-7) ^ S = quadChar (ZMod p) (-7) ^ k := by
    have hmod (m : ℕ) : quadChar (ZMod p) (-7) ^ m = quadChar (ZMod p) (-7) ^ (m % 2) := by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      rw [pow_add, pow_mul, h7z_sq, one_pow, one_mul]
    rw [hmod S, hmod k, geom_sum_sq_mod_two_of_odd hodd_p k]
  have hcast :
      ((quadChar (GaloisField p (2 * k)) (-1 + 2 * s) : ℤ) : GaloisField p (2 * k)) =
        (((quadChar (ZMod p) (-7) ^ k : ℤ)) : GaloisField p (2 * k)) := by
    rw [quadChar_eq_pow_of_char_ne_two' hcharE, GaloisField.card p (2 * k) (by omega),
      pow_even_div_two_decomp hodd_p k, pow_mul, hnorm, pow_mul, h7_pow, ← Int.cast_pow, hS_pow]
  have hadd_ne : -1 + 2 * s ≠ 0 := by
    have hprod : (-1 + 2 * s) * (-1 - 2 * s) = -7 := by linear_combination -4 * hs
    exact left_ne_zero_of_mul
      (hprod ▸ neg_seven_ne_zero_of_ne_seven (F := GaloisField p (2 * k)) hp7)
  have hu : quadChar (GaloisField p (2 * k)) (-1 + 2 * s) ^ 2 = 1 := quadChar_sq_one hadd_ne
  have hv : (quadChar (ZMod p) (-7) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h7z_sq, one_pow]
  have hne : (-1 : GaloisField p (2 * k)) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hcharE
  rcases sq_eq_one_iff.mp hu with h1 | h1 <;> rcases sq_eq_one_iff.mp hv with h2' | h2'
  · rw [h1, h2']
  · exfalso; rw [h1, h2'] at hcast; exact hne (by simpa using hcast.symm)
  · exfalso; rw [h1, h2'] at hcast; exact hne (by simpa using hcast)
  · rw [h1, h2']

/-- Quadratic-subfield parity criterion when $(\frac{2}{p}) = -1$: over $\mathbb{F}_{p^n}$
($p \ge 3$, $n > 0$) with $\eta(2) = \eta(-7) = 1$, $\eta(-1 + 2\sqrt{2}) = 1$ holds in
$\mathbb{F}_{p^n}$ if and only if it holds in $\mathbb{F}_{p^2}$ or $4 \mid n$. -/
theorem exists_sq_eq_two_quadChar_galoisField_of_zmod_neg_one {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hn : 0 < n) (h2 : quadChar (GaloisField p n) 2 = 1)
    (h7 : quadChar (GaloisField p n) (-7) = 1) (h2p : quadChar (ZMod p) 2 = -1) :
    (∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1) ↔
      (∃ s₂ : GaloisField p 2, s₂ ^ 2 = 2 ∧ quadChar (GaloisField p 2) (-1 + 2 * s₂) = 1) ∨
        4 ∣ n := by
  obtain ⟨k, hk⟩ := even_of_quadChar_two_galoisField_of_zmod_neg_one hp hn h2 h2p
  have hk_eq : n = 2 * k := by omega
  have hk_pos : 0 < k := by omega
  have hp7 : p ≠ 7 := fun h ↦ by
    subst h
    have h0 : (-7 : GaloisField 7 n) = 0 := by
      rw [neg_eq_zero]; exact CharP.cast_eq_zero (GaloisField 7 n) 7
    rw [h0, quadChar_zero] at h7; exact zero_ne_one h7
  have h7z_ne : (-7 : ZMod p) ≠ 0 := neg_seven_ne_zero_of_ne_seven hp7
  have h2_gf2 : quadChar (GaloisField p 2) 2 = 1 := by
    have hc := quadChar_natCast_galoisField p 2 (by omega) (by decide) 2
    simpa only [Nat.cast_ofNat, h2p, even_two.neg_one_pow] using hc
  have h7_gf2 : quadChar (GaloisField p 2) (-7) = 1 := by
    have hc := quadChar_intCast_galoisField p 2 (by omega) (by decide) (-7)
    simp only [Int.cast_neg, Int.cast_ofNat] at hc
    rwa [quadChar_sq_one h7z_ne] at hc
  have h2_gf2_ne : (2 : GaloisField p 2) ≠ 0 :=
    Ring.two_ne_zero (by rw [ringChar.eq (GaloisField p 2) p]; omega)
  obtain ⟨s₂, hs₂⟩ := (quadChar_one_iff_isSquare h2_gf2_ne).mp h2_gf2
  have hs₂_sq : s₂ ^ 2 = 2 := by rw [sq, ← hs₂]
  have hrhs_gf2 :
      (∃ s₂' : GaloisField p 2, s₂' ^ 2 = 2 ∧ quadChar (GaloisField p 2) (-1 + 2 * s₂') = 1) ↔
        quadChar (ZMod p) (-7) = 1 := by
    rw [exists_sq_eq_two_quadChar_eq_one_iff_forall h2_gf2 h7_gf2]
    have hval₂ := quadChar_split_galoisField_two_mul (k := 1) hp (by decide) h2p hp7 hs₂_sq
    rw [pow_one] at hval₂
    exact ⟨fun hall ↦ hval₂ ▸ hall s₂ hs₂_sq, fun hq7 s' hs' ↦
      (exists_sq_eq_two_quadChar_eq_one_iff_forall h2_gf2 h7_gf2).mp
        ⟨s₂, hs₂_sq, hval₂.trans hq7⟩ s' hs'⟩
  subst hk_eq
  have h2_gfn_ne : (2 : GaloisField p (2 * k)) ≠ 0 :=
    Ring.two_ne_zero (by rw [ringChar.eq (GaloisField p (2 * k)) p]; omega)
  obtain ⟨s, hs⟩ := (quadChar_one_iff_isSquare h2_gfn_ne).mp h2
  have hs_sq : s ^ 2 = 2 := by rw [sq, ← hs]
  have hval_k := quadChar_split_galoisField_two_mul hp hk_pos h2p hp7 hs_sq
  have hlhs :
      (∃ s' : GaloisField p (2 * k),
          s' ^ 2 = 2 ∧ quadChar (GaloisField p (2 * k)) (-1 + 2 * s') = 1) ↔
        quadChar (ZMod p) (-7) ^ k = 1 := by
    rw [exists_sq_eq_two_quadChar_eq_one_iff_forall h2 h7]
    exact ⟨fun hall ↦ hval_k ▸ hall s hs_sq, fun hqk s' hs' ↦
      (exists_sq_eq_two_quadChar_eq_one_iff_forall h2 h7).mp
        ⟨s, hs_sq, hval_k.trans hqk⟩ s' hs'⟩
  have hdvd_iff : Even k ↔ 4 ∣ 2 * k :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩
  rw [hlhs, hrhs_gf2, unit_pow_eq_one_iff (quadChar_sq_one h7z_ne) k, hdvd_iff]

end SplitCriteria

/-! ### 5. Multiple Roots of $g_b(X)$ and Exact Characterization of $T_b = 3$ -/

section MultipleRootsAndCountThree

/-- Pointwise evaluation of the formal derivative of `quarticAuxPoly b`. -/
@[simp, grind =]
theorem eval_derivative_quarticAuxPoly {F : Type*} [Field F] (b x : F) :
    (quarticAuxPoly b).derivative.eval x = 2 * (2 * x ^ 3 + 3 * x ^ 2 + x + b⁻¹) := by
  rw [quarticAuxPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, add_zero, mul_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero]
  ring

/-- Over any field $F$, an element $x_0 \in F$ is a multiple root of `quarticAuxPoly b` if and
only if $g_b(x_0) = 0$ and $g_b'(x_0) = 0$. -/
theorem one_lt_rootMultiplicity_quarticAuxPoly_iff {F : Type*} [Field F] (b x₀ : F) :
    1 < (quarticAuxPoly b).rootMultiplicity x₀ ↔
      (quarticAuxPoly b).eval x₀ = 0 ∧ (quarticAuxPoly b).derivative.eval x₀ = 0 :=
  Polynomial.one_lt_rootMultiplicity_iff_isRoot (quarticAuxPoly_ne_zero b)

private lemma quad_and_cube_of_sq_eq_neg_three {F : Type*} [Field F] (hF2 : ringChar F ≠ 2)
    {b s : F} (hb0 : b ≠ 0) (hs : s ^ 2 = -3) (hb : b = -3 * s) :
    let x₀ : F := -(2 : F)⁻¹ + (6 : F)⁻¹ * s
    3 * x₀ ^ 2 + 3 * x₀ + 1 = 0 ∧ b⁻¹ = x₀ ^ 3 := by
  intro x₀
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h3 : (3 : F) ≠ 0 := fun h ↦ hb0 (by rw [hb, h, neg_zero, zero_mul])
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hlin : 6 * x₀ + 3 = s := by
    dsimp only [x₀]
    rw [show (6 : F)⁻¹ = (2 : F)⁻¹ * (3 : F)⁻¹ by
      rw [show (6 : F) = 3 * 2 by norm_num, mul_inv_rev]]
    simp only [inv_eq_one_div]; field_simp; ring
  have hquad : 3 * x₀ ^ 2 + 3 * x₀ + 1 = 0 := by
    have h12 : (12 : F) ≠ 0 := by rw [show (12 : F) = 2 * 6 by norm_num]; exact mul_ne_zero h2 h6
    apply mul_left_cancel₀ h12
    rw [mul_zero]
    linear_combination (6 * x₀ + 3 + s) * hlin + hs
  have hbi : b⁻¹ = x₀ ^ 3 := by
    have hmul : b * x₀ ^ 3 = 1 := by
      rw [hb, ← hlin]
      linear_combination (-6 * x₀ ^ 2 + 3 * x₀ - 1) * hquad
    exact inv_eq_of_mul_eq_one_right hmul
  exact ⟨hquad, hbi⟩

private lemma quarticAuxPoly_eq_sq_mul_of_quad {F : Type*} [Field F] {b x₀ : F}
    (hquad : 3 * x₀ ^ 2 + 3 * x₀ + 1 = 0) (hbi : b⁻¹ = x₀ ^ 3) :
    quarticAuxPoly b =
      (Polynomial.X - Polynomial.C x₀) ^ 2 *
        (Polynomial.X ^ 2 + Polynomial.C (2 * x₀ + 2) * Polynomial.X + Polynomial.C x₀) := by
  have hc2 : (-3 * x₀ ^ 2 - 3 * x₀ : F) = 1 := by linear_combination -hquad
  calc
    quarticAuxPoly b =
        Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 3 +
          Polynomial.C (-3 * x₀ ^ 2 - 3 * x₀) * Polynomial.X ^ 2 +
          Polynomial.C (2 * x₀ ^ 3) * Polynomial.X + Polynomial.C (x₀ ^ 3) := by
      rw [quarticAuxPoly_def, hbi, hc2, map_one, one_mul]
    _ = (Polynomial.X - Polynomial.C x₀) ^ 2 *
          (Polynomial.X ^ 2 + Polynomial.C (2 * x₀ + 2) * Polynomial.X + Polynomial.C x₀) := by
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      ring

private lemma multiple_root_param_of_ne_zero {F : Type*} [Field F] (hF2 : ringChar F ≠ 2)
    {b x₀ : F} (hb0 : b ≠ 0) (hmul : 1 < (quarticAuxPoly b).rootMultiplicity x₀) :
    ringChar F ≠ 3 ∧
      ∃ s : F, s ^ 2 = -3 ∧ x₀ = -(2 : F)⁻¹ + (6 : F)⁻¹ * s ∧ b = -3 * s := by
  obtain ⟨hg, hgd⟩ := (one_lt_rootMultiplicity_quarticAuxPoly_iff b x₀).mp hmul
  have hx0 : x₀ ≠ 0 := fun h ↦ eval_quarticAuxPoly_zero_ne_zero hb0 (h ▸ hg)
  have hx1 : x₀ + 1 ≠ 0 := fun h ↦
    eval_quarticAuxPoly_neg_one_ne_zero hb0 ((eq_neg_of_add_eq_zero_left h) ▸ hg)
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  rw [eval_derivative_quarticAuxPoly, mul_eq_zero, or_iff_right h2] at hgd
  rw [eval_quarticAuxPoly] at hg
  have hprod : x₀ * (x₀ + 1) * (3 * x₀ ^ 2 + 3 * x₀ + 1) = 0 := by
    linear_combination (2 * x₀ + 1) * hgd - hg
  have hquad : 3 * x₀ ^ 2 + 3 * x₀ + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hx0 hx1)
  have h3_ne : (3 : F) ≠ 0 := fun h3 ↦
    one_ne_zero (by rw [h3] at hquad; linear_combination hquad)
  have hF3 : ringChar F ≠ 3 := by
    intro hc
    have : CharP F 3 := hc ▸ ringChar.charP F
    exact h3_ne (CharP.cast_eq_zero F 3)
  set s : F := 6 * x₀ + 3
  have hs_sq : s ^ 2 = -3 := by dsimp only [s]; linear_combination 12 * hquad
  have hx₀_eq : x₀ = -(2 : F)⁻¹ + (6 : F)⁻¹ * s := by
    dsimp only [s]
    rw [show (6 : F)⁻¹ = (2 : F)⁻¹ * (3 : F)⁻¹ by
      rw [show (6 : F) = 3 * 2 by norm_num, mul_inv_rev]]
    simp only [inv_eq_one_div]; field_simp; ring
  have hbi_cube : b⁻¹ = x₀ ^ 3 := by linear_combination hgd - x₀ * hquad
  have hb_eq : b = -3 * s := by
    have hmul1 : b⁻¹ * (-3 * s) = 1 := by
      rw [hbi_cube]; dsimp only [s]
      linear_combination (-6 * x₀ ^ 2 + 3 * x₀ - 1) * hquad
    exact mul_left_cancel₀ (inv_ne_zero hb0) (by rw [inv_mul_cancel₀ hb0, hmul1])
  exact ⟨hF3, s, hs_sq, hx₀_eq, hb_eq⟩

/-- Pointwise characterization of multiple roots of $g_b(X)$ over $\mathbb{F}_{p^n}$ ($p \ge 3$)
for $b \in \mathbb{F}_{p^n} \setminus \{0, 1, -1\}$. -/
theorem one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) {b : GaloisField p n} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1)
    (x₀ : GaloisField p n) :
    1 < (quarticAuxPoly b).rootMultiplicity x₀ ↔
      p ≠ 7 ∧ ∃ s : GaloisField p n,
        s ^ 2 = -3 ∧ x₀ = -(2 : GaloisField p n)⁻¹ + (6 : GaloisField p n)⁻¹ * s ∧ b = -3 * s := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  constructor
  · intro hmul
    obtain ⟨_, s, hs, hx₀, hb⟩ := multiple_root_param_of_ne_zero hF2 hb0 hmul
    have hp7 : p ≠ 7 := by
      rintro rfl
      have h7 : (7 : GaloisField 7 n) = 0 := CharP.cast_eq_zero (GaloisField 7 n) 7
      have hbsq : (b - 1) * (b + 1) = 0 := by rw [hb]; linear_combination 9 * hs - 4 * h7
      rcases mul_eq_zero.mp hbsq with h1 | hm1
      · exact hb1 (sub_eq_zero.mp h1)
      · exact hbm1 (eq_neg_of_add_eq_zero_left hm1)
    exact ⟨hp7, s, hs, hx₀, hb⟩
  · rintro ⟨_, s, hs, rfl, hb⟩
    obtain ⟨hquad, hbi⟩ := quad_and_cube_of_sq_eq_neg_three hF2 hb0 hs hb
    have hdvd : (Polynomial.X - Polynomial.C
        (-(2 : GaloisField p n)⁻¹ + (6 : GaloisField p n)⁻¹ * s)) ^ 2 ∣ quarticAuxPoly b :=
      ⟨_, quarticAuxPoly_eq_sq_mul_of_quad hquad hbi⟩
    exact Nat.lt_of_succ_le
      ((Polynomial.le_rootMultiplicity_iff (quarticAuxPoly_ne_zero b)).mpr hdvd)

/-- Fixed-$b$ characterization of when $g_b(X)$ ($b \in \mathbb{F}_{p^n} \setminus \{0, 1, -1\}$)
has a multiple root in $\mathbb{F}_{p^n}$ ($p \ge 3$). -/
theorem exists_one_lt_rootMultiplicity_quarticAuxPoly_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {b : GaloisField p n} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    (∃ x₀ : GaloisField p n, 1 < (quarticAuxPoly b).rootMultiplicity x₀) ↔
      p ≠ 7 ∧ quadChar (GaloisField p n) (-3) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = -3 ∧ b = -3 * s := by
  constructor
  · rintro ⟨x₀, hx₀⟩
    obtain ⟨hp7, s, hs, _, hb⟩ :=
      (one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff hp hb0 hb1 hbm1 x₀).mp hx₀
    have hs0 : s ≠ 0 := fun h ↦ hb0 (by rw [hb, h, mul_zero])
    exact ⟨hp7, hs ▸ quadChar_sq_one' hs0, s, hs, hb⟩
  · rintro ⟨hp7, _, s, hs, hb⟩
    exact ⟨_, (one_lt_rootMultiplicity_quarticAuxPoly_galoisField_iff hp hb0 hb1 hbm1 _).mpr
      ⟨hp7, s, hs, rfl, hb⟩⟩

/-- Existential-over-$b$ characterization: over $\mathbb{F}_{p^n}$ ($p \ge 3$), there exists
$b \in \mathbb{F}_{p^n} \setminus \{0, 1, -1\}$ such that $g_b(X)$ has a multiple root in
$\mathbb{F}_{p^n}$ if and only if $p \neq 7$ and $\eta(-3) = 1$. -/
theorem exists_ne_and_one_lt_rootMultiplicity_quarticAuxPoly_iff {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) :
    (∃ b : GaloisField p n, b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧
        ∃ x₀ : GaloisField p n, 1 < (quarticAuxPoly b).rootMultiplicity x₀) ↔
      p ≠ 7 ∧ quadChar (GaloisField p n) (-3) = 1 := by
  constructor
  · rintro ⟨b, hb0, hb1, hbm1, hex⟩
    obtain ⟨hp7, hq3, _⟩ :=
      (exists_one_lt_rootMultiplicity_quarticAuxPoly_iff hp hb0 hb1 hbm1).mp hex
    exact ⟨hp7, hq3⟩
  · rintro ⟨hp7, hq3⟩
    have h3_ne : (-3 : GaloisField p n) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [hq3]; decide)
    obtain ⟨s, hs⟩ := (quadChar_one_iff_isSquare h3_ne).mp hq3
    have hs_sq : s ^ 2 = -3 := by rw [sq, ← hs]
    have hs0 : s ≠ 0 := fun h ↦ h3_ne (by rw [← hs_sq, h, sq, mul_zero])
    set b : GaloisField p n := -3 * s
    have hb0 : b ≠ 0 := mul_ne_zero h3_ne hs0
    have hbsq_ne : b ^ 2 ≠ 1 := by
      intro h1
      have h28 : ((28 : ℕ) : GaloisField p n) = 0 := by
        dsimp only [b] at h1; linear_combination 9 * hs_sq - h1
      have hdvd : p ∣ 28 := (CharP.cast_eq_zero_iff (GaloisField p n) p 28).mp h28
      have hp_prime : p.Prime := Fact.out
      rcases hp_prime.dvd_mul.mp (show p ∣ 4 * 7 by omega) with hd4 | hd7
      · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hp_prime.dvd_of_dvd_pow (n := 2) hd4)
        omega
      · rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hd7 with rfl | rfl
        · omega
        · exact hp7 rfl
    have hb1 : b ≠ 1 := fun h ↦ hbsq_ne (by rw [h, one_pow])
    have hbm1 : b ≠ -1 := fun h ↦ hbsq_ne (by rw [h, neg_one_sq])
    exact ⟨b, hb0, hb1, hbm1,
      (exists_one_lt_rootMultiplicity_quarticAuxPoly_iff hp hb0 hb1 hbm1).mpr
        ⟨hp7, hq3, s, hs_sq, rfl⟩⟩

/-- Local primality witness `Fact (Nat.Prime 13)` for $\mathbb{F}_{13}$. -/
local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- On $\mathbb{F}_{13}$, $2 \notin \{0, 1, -1\}$. -/
theorem two_ne_zero_one_neg_one_galoisField_thirteen :
    (2 : GaloisField 13 1) ≠ 0 ∧ (2 : GaloisField 13 1) ≠ 1 ∧ (2 : GaloisField 13 1) ≠ -1 := by
  have h13 : ¬ ((13 : ℕ) ∣ 2) ∧ ¬ ((13 : ℕ) ∣ 1) ∧ ¬ ((13 : ℕ) ∣ 3) := by decide
  refine ⟨fun h ↦ h13.1 ((CharP.cast_eq_zero_iff (GaloisField 13 1) 13 2).mp (by exact_mod_cast h)),
    fun h ↦ h13.2.1 ((CharP.cast_eq_zero_iff (GaloisField 13 1) 13 1).mp
      (by linear_combination h)),
    fun h ↦ h13.2.2 ((CharP.cast_eq_zero_iff (GaloisField 13 1) 13 3).mp
      (by linear_combination h))⟩

/-- On $\mathbb{F}_{13}$, $-3 = 6^2$ is a nonzero square, so $\eta(-3) = 1$. -/
theorem quadChar_neg_three_galoisField_thirteen_one :
    quadChar (GaloisField 13 1) (-3) = 1 := by
  have h13 : (13 : GaloisField 13 1) = 0 := CharP.cast_eq_zero (GaloisField 13 1) 13
  have h6_ne : (6 : GaloisField 13 1) ≠ 0 := fun h6 ↦
    (by decide : ¬ ((13 : ℕ) ∣ 6))
      ((CharP.cast_eq_zero_iff (GaloisField 13 1) 13 6).mp (by exact_mod_cast h6))
  rw [show (-3 : GaloisField 13 1) = 6 ^ 2 by linear_combination -3 * h13]
  exact quadChar_sq_one' h6_ne

/-- Fixed-$b$ sharpness witness on $\mathbb{F}_{13}$: although $13 \neq 7$, $\eta(-3) = 1$, and
$2 \notin \{0, 1, -1\}$, the polynomial $g_2(X)$ has no multiple root in $\mathbb{F}_{13}$. -/
theorem not_exists_one_lt_rootMultiplicity_quarticAuxPoly_thirteen_two :
    ¬ ∃ x₀ : GaloisField 13 1, 1 < (quarticAuxPoly (2 : GaloisField 13 1)).rootMultiplicity x₀ := by
  obtain ⟨hb0, hb1, hbm1⟩ := two_ne_zero_one_neg_one_galoisField_thirteen
  rw [exists_one_lt_rootMultiplicity_quarticAuxPoly_iff (by decide : 3 ≤ 13) hb0 hb1 hbm1]
  rintro ⟨_, _, s, hs, hb⟩
  have h31 : ((31 : ℕ) : GaloisField 13 1) = 0 := by
    have hb2 : (2 : GaloisField 13 1) ^ 2 = (-3 * s) ^ 2 := congrArg (· ^ 2) hb
    linear_combination hb2 + 9 * hs
  have hdvd : 13 ∣ 31 := (CharP.cast_eq_zero_iff (GaloisField 13 1) 13 31).mp h31
  revert hdvd; decide

private lemma quarticAuxRootCount_cast_of_sq_eq_neg_three {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {b s : F} (hb0 : b ≠ 0) (hs : s ^ 2 = -3) (hb : b = -3 * s) :
    (quarticAuxRootCount b : ℤ) = 2 + quadChar F 6 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h3 : (3 : F) ≠ 0 := fun h ↦ hb0 (by rw [hb, h, neg_zero, zero_mul])
  obtain ⟨hquad, hbi⟩ := quad_and_cube_of_sq_eq_neg_three hF2 hb0 hs hb
  set x₀ : F := -(2 : F)⁻¹ + (6 : F)⁻¹ * s
  have hfac_eval (x : F) :
      (quarticAuxPoly b).eval x = 0 ↔
        x = x₀ ∨ x ^ 2 + (2 * x₀ + 2) * x + x₀ = 0 := by
    have hpoly := congrArg (Polynomial.eval x) (quarticAuxPoly_eq_sq_mul_of_quad hquad hbi)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hpoly
    rw [hpoly, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have hdisj (x : F) : ¬ (x = x₀ ∧ x ^ 2 + (2 * x₀ + 2) * x + x₀ = 0) := by
    rintro ⟨rfl, hq⟩
    exact one_ne_zero (by linear_combination hquad - hq)
  have hdisc : (2 * x₀ + 2) ^ 2 - 4 * x₀ = 6 * (2 * (3 : F)⁻¹) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h3)
    have hi3 : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
    linear_combination 12 * hquad - 24 * (3 * (3 : F)⁻¹ + 1) * hi3
  have h23_ne : 2 * (3 : F)⁻¹ ≠ 0 := mul_ne_zero h2 (inv_ne_zero h3)
  rw [quarticAuxRootCount_def, Nat.card_congr (Equiv.subtypeEquivRight hfac_eval),
    natCard_or_of_disjoint hdisj, natCard_subtype_eq, Nat.cast_add, Nat.cast_one,
    natCard_monic_quadratic_eq_zero hF2, hdisc, map_mul, quadChar_sq_one' h23_ne, mul_one]
  ring

private lemma exists_multiple_root_of_quarticAuxRootCount_eq_three {F : Type*} [Field F] [Finite F]
    {b : F} (hc : quarticAuxRootCount b = 3) :
    ∃ x₀ : F, 1 < (quarticAuxPoly b).rootMultiplicity x₀ := by
  classical
  let _ := Fintype.ofFinite F
  set f := quarticAuxPoly b
  have hf_deg : f.natDegree = 4 := natDegree_quarticAuxPoly b
  have htoFin : f.roots.toFinset.card = 3 := by
    rw [quarticAuxRootCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    rw [← hc]
    congr 1; ext x; dsimp only [f]
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots (quarticAuxPoly_ne_zero b),
      Polynomial.IsRoot.def, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨q, _, hdeg, hq_roots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul f
  have hq_deg_ne_one : q.natDegree ≠ 1 := by
    intro hq1
    obtain ⟨a, ha, c, rfl⟩ := Polynomial.natDegree_eq_one.mp hq1
    have hq_ne : Polynomial.C a * Polynomial.X + Polynomial.C c ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun g ↦ g.coeff 1) h0
      simp [ha] at hc1
    have hmem : -c / a ∈ (Polynomial.C a * Polynomial.X + Polynomial.C c).roots := by
      rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      simp [mul_div_cancel₀ _ ha]
    rw [hq_roots] at hmem
    exact Multiset.notMem_zero _ hmem
  have hcard_ge : 3 ≤ f.roots.card := htoFin ▸ Multiset.toFinset_card_le f.roots
  have hcard_eq_four : f.roots.card = 4 := by omega
  by_contra! hle
  have hsum : f.roots.card = ∑ x ∈ f.roots.toFinset, Multiset.count x f.roots := by
    conv_lhs => rw [← Multiset.sum_count_eq_card (s := f.roots.toFinset)
      (fun x hx ↦ Multiset.mem_toFinset.mpr hx)]
  have hle_sum : (∑ x ∈ f.roots.toFinset, Multiset.count x f.roots) ≤ f.roots.toFinset.card := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun x _ ↦ ?_).trans ?_
    · rw [Polynomial.count_roots]; exact hle x
    · simp only [Finset.sum_const, smul_eq_mul, mul_one, le_rfl]
  omega

/-- Exact characterization of $T_b = 3$ over $\mathbb{F}_{p^n}$ ($p \ge 3$) for
$b \in \mathbb{F}_{p^n} \setminus \{0, 1, -1\}$. -/
theorem quarticAuxRootCount_eq_three_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {b : GaloisField p n} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    quarticAuxRootCount b = 3 ↔
      p ≠ 7 ∧ quadChar (GaloisField p n) (-3) = 1 ∧ quadChar (GaloisField p n) (-2) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = -3 ∧ (b = 3 * s ∨ b = -3 * s) := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  constructor
  · intro hc
    obtain ⟨x₀, hmul⟩ := exists_multiple_root_of_quarticAuxRootCount_eq_three hc
    obtain ⟨hp7, hq3, s, hs, hb⟩ :=
      (exists_one_lt_rootMultiplicity_quarticAuxPoly_iff hp hb0 hb1 hbm1).mp ⟨x₀, hmul⟩
    have hcast := quarticAuxRootCount_cast_of_sq_eq_neg_three hF2 hb0 hs hb
    rw [hc] at hcast
    have hq6 : quadChar (GaloisField p n) 6 = 1 := by omega
    have hq2 : quadChar (GaloisField p n) (-2) = 1 := by
      have hprod : quadChar (GaloisField p n) (-3) * quadChar (GaloisField p n) (-2) = 1 := by
        rw [← map_mul, show (-3 : GaloisField p n) * (-2) = 6 by norm_num, hq6]
      rwa [hq3, one_mul] at hprod
    exact ⟨hp7, hq3, hq2, s, hs, Or.inr hb⟩
  · rintro ⟨_, hq3, hq2, s, hs, hb_or⟩
    obtain ⟨s', hs', hb'⟩ : ∃ s' : GaloisField p n, s' ^ 2 = -3 ∧ b = -3 * s' := by
      rcases hb_or with rfl | rfl
      · exact ⟨-s, by rw [neg_sq, hs], by ring⟩
      · exact ⟨s, hs, rfl⟩
    have hcast := quarticAuxRootCount_cast_of_sq_eq_neg_three hF2 hb0 hs' hb'
    have hq6 : quadChar (GaloisField p n) 6 = 1 := by
      rw [show (6 : GaloisField p n) = (-3) * (-2) by norm_num, map_mul, hq3, hq2, one_mul]
    rw [hq6] at hcast
    omega

/-- Whenever $b \in \mathbb{F}_{p^n}^\times$ ($p \ge 3$) satisfies $T_b = 2$ (including
$b = \pm 1$), every root of `quarticAuxPoly b` in $\mathbb{F}_{p^n}$ is simple. -/
theorem rootMultiplicity_quarticAuxPoly_le_one_of_quarticAuxRootCount_eq_two {p n : ℕ}
    [Fact p.Prime] (hp : 3 ≤ p) {b : GaloisField p n} (hb0 : b ≠ 0)
    (hc : quarticAuxRootCount b = 2) (x₀ : GaloisField p n) :
    (quarticAuxPoly b).rootMultiplicity x₀ ≤ 1 := by
  by_contra! hmul
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  obtain ⟨_, s, hs, _, hb⟩ := multiple_root_param_of_ne_zero hF2 hb0 hmul
  have hcast := quarticAuxRootCount_cast_of_sq_eq_neg_three hF2 hb0 hs hb
  have h6_ne : (6 : GaloisField p n) ≠ 0 := by
    have h2 : (2 : GaloisField p n) ≠ 0 := Ring.two_ne_zero hF2
    have h3 : (3 : GaloisField p n) ≠ 0 := fun h ↦ hb0 (by rw [hb, h, neg_zero, zero_mul])
    rw [show (6 : GaloisField p n) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  rw [hc] at hcast
  rcases quadChar_dichotomy h6_ne with hq6 | hq6 <;> rw [hq6] at hcast <;> omega

end MultipleRootsAndCountThree

end Papers.arxiv_2108_03088
