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

public import Papers.arxiv_2108_03088.QuarticRoots

/-!
# Depressed Quartic Factorization and Exact Evaluation of $\omega_2$

This module formalizes Section IV.E of `arXiv:2108.03088v1`, establishing the explicit equivalence
between $\mathcal{B} = \{b \in \mathbb{F}_{p^n}^\times : T_b = 2\}$ and
$\mathcal{A} = \{a \in \mathbb{F}_{p^n} : \eta(a^2 - 4) = 1 \wedge \eta(-3 a^2 - 4) = -1\}$, and
determining the differential spectrum frequency $\omega_2$ of $F(x) = x^{p^n - 3}$ for all odd
primes $p \ge 3$ and $n > 0$:

1. **Parameter sets $\mathcal{A}$, $\mathcal{B}$, and depressed quartic $h_b(Y)$**:
   `quarticParamSetA`, `quarticRootTwoSetB`, negation symmetries,
   nonvanishing on $\mathcal{A}$, and $h_b(Y) = Y^4 - 2 Y^2 + 16 b^{-1} Y + 1$
   (`depressedQuarticPoly`) satisfying $h_b(2 x + 1) = 16\,g_b(x)$.
2. **Explicit equivalence $\mathcal{B} \simeq \mathcal{A}$ and image of $\{\pm 1\}$**:
   `quarticRootTwoEquivParamA` via $h_b(Y) = (Y^2 + a Y + c)(Y^2 - a Y + c^{-1})$,
   forward/inverse specifications, root-sum formula $a = y_1 + y_2$, oddness under $b \mapsto -b$,
   $|\mathcal{B}| = |\mathcal{A}|$, and membership $\pm 1 \in \mathcal{B}$ with image
   $\{\pm 2\sqrt{2}\}$ when $\eta(2) = 1$ and $\eta(-7) = -1$.
3. **Cardinality of $\mathcal{A}$ and exact formula for $\omega_2$**:
   evaluations of $|\mathcal{A}|$ for $p = 3$ and $p \ge 5$, `omegaTwoBase`, and the
   unconditional five-branch evaluation of $\omega_2 = \mathrm{diffSpectrumFreq}(F, 2)$ in
   $\mathbb{Z}$ and $\mathbb{Q}$ for all $p \ge 3$ and $n > 0$ (including $(p, n) = (3, 1)$).
4. **Concrete witnesses**: $\mathbb{F}_{17}$ ($A - 2$ branch), $\mathbb{F}_7$ ($A + 2$ branch),
   and $\mathbb{F}_{3^3}$ ($p = 3$, odd $n$).

## Main declarations

- `quarticParamSetA`, `quarticRootTwoSetB`,
  `depressedQuarticPoly`, `eval_depressedQuarticPoly_two_mul_add_one`.
- `quarticRootTwoEquivParamA`, `quarticRootTwoEquivParamA_spec`,
  `quarticRootTwoEquivParamA_eq_add_roots`,
  `quarticRootTwoEquivParamA_symm_spec`,
  `quarticRootTwoEquivParamA_neg`,
  `natCard_quarticRootTwoSetB_eq_paramA`.
- `one_mem_quarticRootTwoSetB`, `neg_one_mem_quarticRootTwoSetB`,
  `quarticRootTwoEquivParamA_one_sq`,
  `quarticRootTwoEquivParamA_neg_one_sq`,
  `pair_quarticRootTwoEquivParamA_one_neg_one`.
- `natCard_quarticParamSetA_three`, `four_mul_natCard_quarticParamSetA`,
  `natCard_quarticParamSetA_rat`, `omegaTwoBase`,
  `natCard_quarticParamSetA_eq_omegaTwoBase`,
  `diffSpectrumFreq_powerSubThree_two_three`,
  `four_mul_diffSpectrumFreq_powerSubThree_two`,
  `diffSpectrumFreq_powerSubThree_two_rat`.

## Source correspondence

- `main.tex` (`arXiv:2108.03088v1`):
  - Eq. (30): `quarticParamSetA`, `quarticParamSetA_def`,
    `mem_quarticParamSetA`, `neg_mem_quarticParamSetA`,
    `ne_zero_of_mem_quarticParamSetA`.
  - Eq. (31): `quarticRootTwoSetB`, `quarticRootTwoSetB_def`,
    `mem_quarticRootTwoSetB`, `neg_mem_quarticRootTwoSetB`.
  - Eq. (32): `depressedQuarticPoly`,
    `depressedQuarticPoly_def`, `eval_depressedQuarticPoly`,
    `monic_depressedQuarticPoly`, `natDegree_depressedQuarticPoly`,
    `depressedQuarticPoly_ne_zero`,
    `eval_depressedQuarticPoly_two_mul_add_one`.
  - Lemma 13, Eqs. (33)–(35):
    `quarticRootTwoEquivParamA`, `quarticRootTwoEquivParamA_spec`,
    `quarticRootTwoEquivParamA_eq_add_roots`,
    `quarticRootTwoEquivParamA_symm_spec`,
    `quarticRootTwoEquivParamA_neg`,
    `natCard_quarticRootTwoSetB_eq_paramA`,
    `one_mem_quarticRootTwoSetB`, `neg_one_mem_quarticRootTwoSetB`,
    `quarticRootTwoEquivParamA_one_sq`,
    `quarticRootTwoEquivParamA_neg_one_sq`,
    `pair_quarticRootTwoEquivParamA_one_neg_one`.
  - Theorem 14, Eq. (36): `natCard_quarticParamSetA_three`,
    `four_mul_natCard_quarticParamSetA`, `natCard_quarticParamSetA_rat`,
    `omegaTwoBase`, `omegaTwoBase_def`,
    `natCard_quarticParamSetA_eq_omegaTwoBase`,
    `diffSpectrumFreq_powerSubThree_two_three`,
    `four_mul_diffSpectrumFreq_powerSubThree_two`,
    `diffSpectrumFreq_powerSubThree_two_rat`.

## Formalization notes

At $(p, n) = (3, 1)$, the intermediate reduction $N(b) = T_b$ used in the proof of Theorem 14
requires $p^n > 3$, while the final formula of Theorem 14 holds unconditionally with $\omega_2 = 0$.
-/

public section

namespace Papers.arxiv_2108_03088

open FiniteField

/-! ### 1. Parameter Sets $\mathcal{A}$, $\mathcal{B}$, and Depressed Quartic $h_b(Y)$ -/

section ParamSetsAndDepressedQuartic

/-- The quadratic-character parameter set
$\mathcal{A} = \{a \in F : \eta(a^2 - 4) = 1 \text{ and } \eta(-3 a^2 - 4) = -1\}$ over a finite
field $F$. -/
def quarticParamSetA (F : Type*) [Field F] [Finite F] : Set F :=
  {a : F | quadChar F (a ^ 2 - 4) = 1 ∧ quadChar F (-3 * a ^ 2 - 4) = -1}

/-- Definitional unfolding of `quarticParamSetA`. -/
theorem quarticParamSetA_def (F : Type*) [Field F] [Finite F] :
    quarticParamSetA F =
      {a : F | quadChar F (a ^ 2 - 4) = 1 ∧ quadChar F (-3 * a ^ 2 - 4) = -1} := by rfl

/-- Membership characterization for `quarticParamSetA`. -/
@[simp, grind =]
theorem mem_quarticParamSetA {F : Type*} [Field F] [Finite F] {a : F} :
    a ∈ quarticParamSetA F ↔
      quadChar F (a ^ 2 - 4) = 1 ∧ quadChar F (-3 * a ^ 2 - 4) = -1 := by rfl

/-- Negation invariance of `quarticParamSetA`: $-a \in \mathcal{A} \leftrightarrow
a \in \mathcal{A}$. -/
theorem neg_mem_quarticParamSetA {F : Type*} [Field F] [Finite F] {a : F} :
    -a ∈ quarticParamSetA F ↔ a ∈ quarticParamSetA F := by
  rw [mem_quarticParamSetA, mem_quarticParamSetA, neg_sq]

/-- Every element of `quarticParamSetA F` is nonzero. -/
theorem ne_zero_of_mem_quarticParamSetA {F : Type*} [Field F] [Finite F] {a : F}
    (ha : a ∈ quarticParamSetA F) : a ≠ 0 := by
  rintro rfl
  obtain ⟨h1, h2⟩ := mem_quarticParamSetA.mp ha
  rw [show (0 : F) ^ 2 - 4 = -4 by ring] at h1
  rw [show -3 * (0 : F) ^ 2 - 4 = -4 by ring] at h2
  omega

/-- The root-count-two parameter set $\mathcal{B} = \{b \in F^\times : T_b = 2\}$ of nonzero
elements $b \in F$ for which `quarticAuxPoly b` has $2$ distinct roots in $F$. -/
def quarticRootTwoSetB (F : Type*) [Field F] : Set F :=
  {b : F | b ≠ 0 ∧ quarticAuxRootCount b = 2}

/-- Definitional unfolding of `quarticRootTwoSetB`. -/
theorem quarticRootTwoSetB_def (F : Type*) [Field F] :
    quarticRootTwoSetB F = {b : F | b ≠ 0 ∧ quarticAuxRootCount b = 2} := by rfl

/-- Membership characterization for `quarticRootTwoSetB`. -/
@[simp, grind =]
theorem mem_quarticRootTwoSetB {F : Type*} [Field F] {b : F} :
    b ∈ quarticRootTwoSetB F ↔ b ≠ 0 ∧ quarticAuxRootCount b = 2 := by rfl

/-- Negation invariance of `quarticRootTwoSetB`: $-b \in \mathcal{B} \leftrightarrow
b \in \mathcal{B}$. -/
theorem neg_mem_quarticRootTwoSetB {F : Type*} [Field F] {b : F} :
    -b ∈ quarticRootTwoSetB F ↔ b ∈ quarticRootTwoSetB F := by
  rw [mem_quarticRootTwoSetB, mem_quarticRootTwoSetB, neg_ne_zero, quarticAuxRootCount_neg]

/-- The depressed monic quartic polynomial $h_b(Y) = Y^4 - 2 Y^2 + 16 b^{-1} Y + 1 \in F[Y]$
obtained from $16\,g_b(X)$ via $Y = 2 X + 1$. -/
noncomputable def depressedQuarticPoly {F : Type*} [Field F] (b : F) : Polynomial F :=
  Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 +
    Polynomial.C (16 * b⁻¹) * Polynomial.X + 1

/-- Definitional unfolding of `depressedQuarticPoly`. -/
theorem depressedQuarticPoly_def {F : Type*} [Field F] (b : F) :
    depressedQuarticPoly b =
      Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 +
        Polynomial.C (16 * b⁻¹) * Polynomial.X + 1 := by rfl

/-- Pointwise evaluation of `depressedQuarticPoly` at $y \in F$. -/
@[simp, grind =]
theorem eval_depressedQuarticPoly {F : Type*} [Field F] (b y : F) :
    (depressedQuarticPoly b).eval y = y ^ 4 - 2 * y ^ 2 + 16 * b⁻¹ * y + 1 := by
  simp only [depressedQuarticPoly_def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]

/-- For every $b \in F$, `depressedQuarticPoly b` is monic. -/
theorem monic_depressedQuarticPoly {F : Type*} [Field F] (b : F) :
    (depressedQuarticPoly b).Monic := by
  rw [depressedQuarticPoly_def]; monicity!

/-- For every $b \in F$, `depressedQuarticPoly b` has natural degree $4$. -/
@[simp, grind =]
theorem natDegree_depressedQuarticPoly {F : Type*} [Field F] (b : F) :
    (depressedQuarticPoly b).natDegree = 4 := by
  rw [depressedQuarticPoly_def]; compute_degree!

/-- For every $b \in F$, `depressedQuarticPoly b` is nonzero. -/
theorem depressedQuarticPoly_ne_zero {F : Type*} [Field F] (b : F) :
    depressedQuarticPoly b ≠ 0 :=
  (monic_depressedQuarticPoly b).ne_zero

/-- Affine change-of-variables identity $h_b(2 x + 1) = 16\,g_b(x)$ relating
`depressedQuarticPoly` and `quarticAuxPoly`. -/
theorem eval_depressedQuarticPoly_two_mul_add_one {F : Type*} [Field F] (b x : F) :
    (depressedQuarticPoly b).eval (2 * x + 1) = 16 * (quarticAuxPoly b).eval x := by
  rw [eval_depressedQuarticPoly, eval_quarticAuxPoly]; ring

end ParamSetsAndDepressedQuartic

/-! ### 2. Explicit Equivalence $\mathcal{B} \simeq \mathcal{A}$ and Image of $\{\pm 1\}$ -/

section EquivalenceBAndA

private def IsDepressedFactor {F : Type*} [Field F] [Finite F] (b a c : F) : Prop :=
  b ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧ quadChar F (a ^ 2 - 4 * c) = -1 ∧
    quadChar F (a ^ 2 - 4 * c⁻¹) = 1 ∧ c + c⁻¹ = a ^ 2 - 2 ∧ a * (c - c⁻¹) = -16 * b⁻¹

private lemma poly_eq_of_isDepressedFactor {F : Type*} [Field F] [Finite F] {b a c : F}
    (hf : IsDepressedFactor b a c) :
    depressedQuarticPoly b =
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c) *
        (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C c⁻¹) := by
  obtain ⟨_, _, hc0, _, _, hsum, hdiff⟩ := hf
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hc2 : c + c⁻¹ - a ^ 2 = -2 := by linear_combination hsum
  have hc1 : 16 * b⁻¹ = -(a * (c - c⁻¹)) := by linear_combination hdiff
  rw [depressedQuarticPoly_def, hc1]
  calc
    Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 +
        Polynomial.C (-(a * (c - c⁻¹))) * Polynomial.X + 1
      = Polynomial.X ^ 4 + Polynomial.C (c + c⁻¹ - a ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (a * c⁻¹ - a * c) * Polynomial.X + Polynomial.C (c * c⁻¹) := by
        rw [hc2, hcc, show a * c⁻¹ - a * c = -(a * (c - c⁻¹)) by ring]
        simp only [map_neg, map_ofNat, map_one]; ring
    _ = (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c) *
          (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C c⁻¹) := by
        simp only [map_add, map_sub, map_mul, map_pow]; ring

private lemma eval_depressed_eq_zero_iff_of_isDepressedFactor {F : Type*} [Field F] [Finite F]
    {b a c : F} (hf : IsDepressedFactor b a c) (y : F) :
    (depressedQuarticPoly b).eval y = 0 ↔ y ^ 2 - a * y + c⁻¹ = 0 := by
  have hpoly := congrArg (Polynomial.eval y) (poly_eq_of_isDepressedFactor hf)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hpoly
  have hirr : y ^ 2 + a * y + c ≠ 0 := fun h0 ↦
    (quadChar_neg_one_iff_not_isSquare.mp hf.2.2.2.1)
      ⟨2 * y + a, by rw [← sq]; linear_combination -4 * h0⟩
  rw [hpoly, mul_eq_zero, or_iff_right hirr]

private lemma mem_quarticParamSetA_of_isDepressedFactor {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {b a c : F} (hf : IsDepressedFactor b a c) :
    a ∈ quarticParamSetA F := by
  obtain ⟨hb0, ha0, hc0, hq_neg, hq_pos, hsum, hdiff⟩ := hf
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have hc_diff_ne : c - c⁻¹ ≠ 0 :=
    right_ne_zero_of_mul (hdiff ▸ mul_ne_zero (neg_ne_zero.mpr h16) (inv_ne_zero hb0))
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  have ha_pos : quadChar F (a ^ 2 - 4) = 1 := by
    rw [show a ^ 2 - 4 = ((c - c⁻¹) / a) ^ 2 by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 ha0)]
      linear_combination -(a ^ 2 + c + c⁻¹ - 2) * hsum + 4 * hcc]
    exact quadChar_sq_one' (div_ne_zero hc_diff_ne ha0)
  have hdisc_prod : (a ^ 2 - 4 * c) * (a ^ 2 - 4 * c⁻¹) = (a ^ 2 - 4) * (-3 * a ^ 2 - 4) := by
    linear_combination -4 * a ^ 2 * hsum + 16 * hcc
  have hq_prod : quadChar F (a ^ 2 - 4) * quadChar F (-3 * a ^ 2 - 4) = -1 := by
    rw [← map_mul, ← hdisc_prod, map_mul, hq_neg, hq_pos, neg_one_mul]
  rw [ha_pos, one_mul] at hq_prod
  exact mem_quarticParamSetA.mpr ⟨ha_pos, hq_prod⟩

private lemma mem_quarticRootTwoSetB_of_isDepressedFactor {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {b a c : F} (hf : IsDepressedFactor b a c) :
    b ∈ quarticRootTwoSetB F := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  refine mem_quarticRootTwoSetB.mpr ⟨hf.1, ?_⟩
  let aff1 : F ≃ F := (Equiv.mulLeft₀ 2 h2).trans (Equiv.addRight 1)
  let aff2 : F ≃ F := (Equiv.mulLeft₀ 2 h2).trans (Equiv.subRight a)
  have hroot_g (x : F) :
      (quarticAuxPoly b).eval x = 0 ↔ (depressedQuarticPoly b).eval (aff1 x) = 0 := by
    change (quarticAuxPoly b).eval x = 0 ↔ (depressedQuarticPoly b).eval (2 * x + 1) = 0
    rw [eval_depressedQuarticPoly_two_mul_add_one, mul_eq_zero, or_iff_right h16]
  have hquad_y (y : F) :
      (depressedQuarticPoly b).eval y = 0 ↔ (aff2 y) ^ 2 = a ^ 2 - 4 * c⁻¹ := by
    rw [eval_depressed_eq_zero_iff_of_isDepressedFactor hf]
    change y ^ 2 - a * y + c⁻¹ = 0 ↔ (2 * y - a) ^ 2 = a ^ 2 - 4 * c⁻¹
    rw [← sub_eq_zero (a := (2 * y - a) ^ 2),
      show (2 * y - a) ^ 2 - (a ^ 2 - 4 * c⁻¹) = 4 * (y ^ 2 - a * y + c⁻¹) by ring,
      mul_eq_zero, or_iff_right h4]
  have hequiv :
      {x : F // (quarticAuxPoly b).eval x = 0} ≃ {z : F // z ^ 2 = a ^ 2 - 4 * c⁻¹} :=
    (Equiv.subtypeEquivRight hroot_g).trans ((aff1.subtypeEquiv fun _ ↦ Iff.rfl).trans
      ((Equiv.subtypeEquivRight hquad_y).trans (aff2.subtypeEquiv fun _ ↦ Iff.rfl)))
  have hcast : (quarticAuxRootCount b : ℤ) = quadChar F (a ^ 2 - 4 * c⁻¹) + 1 := by
    rw [quarticAuxRootCount_def, Nat.card_congr hequiv]
    exact natCard_sq_eq_eq_quadChar_add_one hF2 (a ^ 2 - 4 * c⁻¹)
  rw [hf.2.2.2.2.1] at hcast; omega

private lemma isDepressedFactor_unique_left {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {b a c a' c' : F}
    (hf : IsDepressedFactor b a c) (hf' : IsDepressedFactor b a' c') : a = a' ∧ c = c' := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have hdisc_ne : a ^ 2 - 4 * c⁻¹ ≠ 0 :=
    quadChar_eq_zero_iff.not.mp (by rw [hf.2.2.2.2.1]; decide)
  obtain ⟨u, hu⟩ := (quadChar_one_iff_isSquare hdisc_ne).mp hf.2.2.2.2.1
  have hu_sq : u ^ 2 = a ^ 2 - 4 * c⁻¹ := by rw [sq, ← hu]
  have hu0 : u ≠ 0 := fun h ↦ hdisc_ne (by rw [← hu_sq, h, sq, mul_zero])
  set y₁ : F := (a + u) / 2
  set y₂ : F := (a - u) / 2
  have hy_ne : y₁ ≠ y₂ := fun heq ↦ hu0 <| mul_left_cancel₀ h2 <| by
    have hmul := congrArg (2 * ·) heq; dsimp only [y₁, y₂] at hmul
    rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2] at hmul; linear_combination hmul
  have hy₁_quad : y₁ ^ 2 - a * y₁ + c⁻¹ = 0 := by
    dsimp only [y₁]; apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    rw [mul_zero]; field_simp; linear_combination hu_sq
  have hy₂_quad : y₂ ^ 2 - a * y₂ + c⁻¹ = 0 := by
    dsimp only [y₂]; apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    rw [mul_zero]; field_simp; linear_combination hu_sq
  have hy₁_q' := (eval_depressed_eq_zero_iff_of_isDepressedFactor hf' y₁).mp
    ((eval_depressed_eq_zero_iff_of_isDepressedFactor hf y₁).mpr hy₁_quad)
  have hy₂_q' := (eval_depressed_eq_zero_iff_of_isDepressedFactor hf' y₂).mp
    ((eval_depressed_eq_zero_iff_of_isDepressedFactor hf y₂).mpr hy₂_quad)
  have ha_diff : (y₁ - y₂) * (a - a') = 0 := by
    linear_combination (hy₁_q' - hy₁_quad) - (hy₂_q' - hy₂_quad)
  have ha_eq : a = a' :=
    sub_eq_zero.mp ((mul_eq_zero.mp ha_diff).resolve_left (sub_ne_zero.mpr hy_ne))
  subst ha_eq
  exact ⟨rfl, inv_injective (by linear_combination hy₁_quad - hy₁_q')⟩

private lemma isDepressedFactor_unique_right {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {b b' a c c' : F}
    (hf : IsDepressedFactor b a c) (hf' : IsDepressedFactor b' a c') : b = b' ∧ c = c' := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have hsum_eq : c + c⁻¹ = c' + c'⁻¹ := hf.2.2.2.2.2.1.trans hf'.2.2.2.2.2.1.symm
  have hfac : (c - c') * (c * c' - 1) = 0 := by
    linear_combination c * c' * hsum_eq - c' * (mul_inv_cancel₀ hf.2.2.1) +
      c * (mul_inv_cancel₀ hf'.2.2.1)
  have hc_eq : c = c' := by
    rcases mul_eq_zero.mp hfac with hsub | hmul
    · exact sub_eq_zero.mp hsub
    · exfalso
      have h1 := hf.2.2.2.1
      rw [eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hmul), hf'.2.2.2.2.1] at h1; omega
  subst hc_eq
  have hbinv : -16 * b⁻¹ = -16 * b'⁻¹ := hf.2.2.2.2.2.2.symm.trans hf'.2.2.2.2.2.2
  exact ⟨inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr h16) hbinv), rfl⟩

private lemma eval_derivative_depressedQuarticPoly_two_mul_add_one {F : Type*} [Field F]
    (b x : F) :
    (depressedQuarticPoly b).derivative.eval (2 * x + 1) =
      8 * (quarticAuxPoly b).derivative.eval x := by
  rw [depressedQuarticPoly_def, eval_derivative_quarticAuxPoly]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_one, zero_mul, add_zero, mul_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

private lemma monic_deg_two_decomp {F : Type*} [Field F] {Q : Polynomial F}
    (hmon : Q.Monic) (hdeg : Q.natDegree = 2) :
    Q = Polynomial.X ^ 2 + Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
  ext k; rcases k with _ | _ | _ | k
  · simp
  · simp
  · have hlead : Q.coeff 2 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    simp [hlead]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [show ¬ (k + 3 = 2) by omega]

private lemma exists_isDepressedFactor_of_simple {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {b : F} (hb0 : b ≠ 0) (hc : quarticAuxRootCount b = 2)
    (hmult : ∀ x₀ : F, (quarticAuxPoly b).rootMultiplicity x₀ ≤ 1) :
    ∃ a c : F, IsDepressedFactor b a c := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  set h := depressedQuarticPoly b
  have hh_ne : h ≠ 0 := depressedQuarticPoly_ne_zero b
  have hsimple (y : F) : h.rootMultiplicity y ≤ 1 := by
    by_contra! hmul
    obtain ⟨hy0, hyd0⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hh_ne).mp hmul
    rw [Polynomial.IsRoot.def] at hy0 hyd0
    set x : F := (y - 1) / 2
    have hxy : 2 * x + 1 = y := by dsimp only [x]; rw [mul_div_cancel₀ _ h2, sub_add_cancel]
    rw [← hxy, eval_depressedQuarticPoly_two_mul_add_one, mul_eq_zero, or_iff_right h16] at hy0
    rw [← hxy, eval_derivative_depressedQuarticPoly_two_mul_add_one, mul_eq_zero,
      or_iff_right h8] at hyd0
    exact absurd ((one_lt_rootMultiplicity_quarticAuxPoly_iff b x).mpr ⟨hy0, hyd0⟩)
      (not_lt.mpr (hmult x))
  let aff : F ≃ F := (Equiv.mulLeft₀ 2 h2).trans (Equiv.addRight 1)
  have hcard_h : Nat.card {y : F // h.eval y = 0} = 2 := by
    have hiff (x : F) : (quarticAuxPoly b).eval x = 0 ↔ h.eval (aff x) = 0 := by
      change (quarticAuxPoly b).eval x = 0 ↔ h.eval (2 * x + 1) = 0
      rw [eval_depressedQuarticPoly_two_mul_add_one, mul_eq_zero, or_iff_right h16]
    rw [← Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
      (aff.subtypeEquiv fun _ ↦ Iff.rfl)), ← quarticAuxRootCount_def, hc]
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard_h
  obtain ⟨y₁, y₂, hy_ne, hfinset⟩ := Finset.card_eq_two.mp hcard_h
  have hy₁ : h.eval y₁ = 0 :=
    (Finset.mem_filter.mp (by rw [hfinset]; simp : y₁ ∈ Finset.univ.filter _)).2
  have hy₂ : h.eval y₂ = 0 :=
    (Finset.mem_filter.mp (by rw [hfinset]; simp : y₂ ∈ Finset.univ.filter _)).2
  have hroots_exhaust (z : F) (hz : h.eval z = 0) : z = y₁ ∨ z = y₂ := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (hfinset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩ : z ∈ ({y₁, y₂} : Finset F))
  obtain ⟨P₁, hP₁⟩ := Polynomial.dvd_iff_isRoot.mpr (show h.IsRoot y₁ from hy₁)
  have hP₁_y₂ : P₁.eval y₂ = 0 := by
    have hev := congrArg (Polynomial.eval y₂) hP₁
    rw [hy₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hy_ne.symm)
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show P₁.IsRoot y₂ from hP₁_y₂)
  have hh_fac : h = ((Polynomial.X - Polynomial.C y₁) * (Polynomial.X - Polynomial.C y₂)) * Q := by
    rw [hP₁, hQ, mul_assoc]
  have hlin_mon : ((Polynomial.X - Polynomial.C y₁) * (Polynomial.X - Polynomial.C y₂)).Monic :=
    (Polynomial.monic_X_sub_C y₁).mul (Polynomial.monic_X_sub_C y₂)
  have hlin_deg :
      ((Polynomial.X - Polynomial.C y₁) * (Polynomial.X - Polynomial.C y₂)).natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y₁) (Polynomial.X_sub_C_ne_zero y₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic.def]
    have hlead := congrArg Polynomial.leadingCoeff hh_fac
    rwa [Polynomial.leadingCoeff_mul, (monic_depressedQuarticPoly b).leadingCoeff,
      hlin_mon.leadingCoeff, one_mul, eq_comm] at hlead
  have hQ_deg : Q.natDegree = 2 := by
    have hdeg := congrArg Polynomial.natDegree hh_fac
    rw [natDegree_depressedQuarticPoly, Polynomial.natDegree_mul hlin_mon.ne_zero hQ_mon.ne_zero,
      hlin_deg] at hdeg
    omega
  have hQ_noroot (z : F) : Q.eval z ≠ 0 := fun hz ↦ by
    have hhz : h.eval z = 0 := by rw [hh_fac, Polynomial.eval_mul, hz, mul_zero]
    obtain ⟨L, hL⟩ := Polynomial.dvd_iff_isRoot.mpr (show Q.IsRoot z from hz)
    rcases hroots_exhaust z hhz with rfl | rfl
    · have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ h :=
        ⟨(Polynomial.X - Polynomial.C y₂) * L, by rw [hh_fac, hL]; ring⟩
      exact absurd (hsimple z) (not_le.mpr ((Polynomial.le_rootMultiplicity_iff hh_ne).mpr hdvd))
    · have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ h :=
        ⟨(Polynomial.X - Polynomial.C y₁) * L, by rw [hh_fac, hL]; ring⟩
      exact absurd (hsimple z) (not_le.mpr ((Polynomial.le_rootMultiplicity_iff hh_ne).mpr hdvd))
  set q₁ := Q.coeff 1; set c := Q.coeff 0; set a := y₁ + y₂; set d := y₁ * y₂
  have hQ_eq : Q = Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C c :=
    monic_deg_two_decomp hQ_mon hQ_deg
  have hdiff_zero :
      Polynomial.C (a - q₁) * Polynomial.X ^ 3 +
        Polynomial.C (-2 - (c - a * q₁ + d)) * Polynomial.X ^ 2 +
        Polynomial.C (16 * b⁻¹ - (d * q₁ - a * c)) * Polynomial.X +
        Polynomial.C (1 - d * c) = 0 := by
    have hsub : depressedQuarticPoly b -
        ((Polynomial.X - Polynomial.C y₁) * (Polynomial.X - Polynomial.C y₂)) * Q = 0 :=
      sub_eq_zero.mpr hh_fac
    rw [depressedQuarticPoly_def, hQ_eq] at hsub
    rwa [← show Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 +
          Polynomial.C (16 * b⁻¹) * Polynomial.X + 1 -
        ((Polynomial.X - Polynomial.C y₁) * (Polynomial.X - Polynomial.C y₂)) *
          (Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C c) =
        Polynomial.C (a - q₁) * Polynomial.X ^ 3 +
          Polynomial.C (-2 - (c - a * q₁ + d)) * Polynomial.X ^ 2 +
          Polynomial.C (16 * b⁻¹ - (d * q₁ - a * c)) * Polynomial.X +
          Polynomial.C (1 - d * c) by
      dsimp only [a, d]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]; ring]
  have hcoeff (k : ℕ) := congrArg (fun p ↦ p.coeff k) hdiff_zero
  have hc3 := hcoeff 3; have hc2 := hcoeff 2; have hc1 := hcoeff 1; have hc0 := hcoeff 0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc3 hc2 hc1 hc0
  norm_num at hc3 hc2 hc1 hc0
  have hq₁_eq : q₁ = a := by linear_combination -hc3
  have hdc : d * c = 1 := by linear_combination -hc0
  have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hdc ▸ one_ne_zero)
  have hd_eq : d = c⁻¹ := eq_inv_of_mul_eq_one_left hdc
  have hsum : c + c⁻¹ = a ^ 2 - 2 := by rw [hq₁_eq, hd_eq] at hc2; linear_combination -hc2
  have hac_diff : a * (c - c⁻¹) = -16 * b⁻¹ := by
    rw [hq₁_eq, hd_eq] at hc1; linear_combination hc1
  have ha_ne : a ≠ 0 :=
    left_ne_zero_of_mul (hac_diff ▸ mul_ne_zero (neg_ne_zero.mpr h16) (inv_ne_zero hb0))
  have hq_neg : quadChar F (a ^ 2 - 4 * c) = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨u, hu⟩
    apply hQ_noroot ((u - a) / 2); rw [hQ_eq, hq₁_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    apply mul_left_cancel₀ (pow_ne_zero 2 h2); rw [mul_zero]; field_simp; linear_combination -hu
  have hq_pos : quadChar F (a ^ 2 - 4 * c⁻¹) = 1 := by
    rw [show a ^ 2 - 4 * c⁻¹ = (y₁ - y₂) ^ 2 by rw [← hd_eq]; dsimp only [a, d]; ring]
    exact quadChar_sq_one' (sub_ne_zero.mpr hy_ne)
  exact ⟨a, c, hb0, ha_ne, hc_ne, hq_neg, hq_pos, hsum, hac_diff⟩

private lemma exists_isDepressedFactor_of_mem_B {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {b : GaloisField p n} (hb : b ∈ quarticRootTwoSetB (GaloisField p n)) :
    ∃ a c : GaloisField p n, IsDepressedFactor b a c :=
  exists_isDepressedFactor_of_simple (by rw [ringChar.eq (GaloisField p n) p]; omega) hb.1 hb.2
    (rootMultiplicity_quarticAuxPoly_le_one_of_quarticAuxRootCount_eq_two hp hb.1 hb.2)

private lemma exists_isDepressedFactor_of_mem_A {F : Type*} [Field F] [Finite F]
    (hF2 : ringChar F ≠ 2) {a : F} (ha : a ∈ quarticParamSetA F) :
    ∃ b c : F, IsDepressedFactor b a c := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_quarticParamSetA ha
  obtain ⟨ha_pos, ha_neg⟩ := mem_quarticParamSetA.mp ha
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have ha4_ne : a ^ 2 - 4 ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [ha_pos]; decide)
  obtain ⟨t, ht⟩ := (quadChar_one_iff_isSquare ha4_ne).mp ha_pos
  have ht_sq : t ^ 2 = a ^ 2 - 4 := by rw [sq, ← ht]
  have ht0 : t ≠ 0 := fun h ↦ ha4_ne (by rw [← ht_sq, h, sq, mul_zero])
  set u : F := a * t
  have hu0 : u ≠ 0 := mul_ne_zero ha0 ht0
  have hu_sq : u ^ 2 = (a ^ 2 - 2) ^ 2 - 4 := by dsimp only [u]; linear_combination a ^ 2 * ht_sq
  set c₁ : F := (a ^ 2 - 2 + u) / 2
  set c₂ : F := (a ^ 2 - 2 - u) / 2
  have hc_prod : c₁ * c₂ = 1 := by
    dsimp only [c₁, c₂]; rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2 h2)]
    linear_combination -hu_sq
  have hc₁_ne : c₁ ≠ 0 := left_ne_zero_of_mul (hc_prod ▸ one_ne_zero)
  have hc₂_ne : c₂ ≠ 0 := right_ne_zero_of_mul (hc_prod ▸ one_ne_zero)
  have hc₁_inv : c₁⁻¹ = c₂ := inv_eq_of_mul_eq_one_right hc_prod
  have hc₂_inv : c₂⁻¹ = c₁ := inv_eq_of_mul_eq_one_left hc_prod
  have hc_sum : c₁ + c₂ = a ^ 2 - 2 := by
    dsimp only [c₁, c₂]; rw [← add_div, div_eq_iff h2]; ring
  have hc_diff₁ : c₁ - c₂ = u := by
    dsimp only [c₁, c₂]; rw [← sub_div, div_eq_iff h2]; ring
  have hdisc_prod : (a ^ 2 - 4 * c₁) * (a ^ 2 - 4 * c₂) = (a ^ 2 - 4) * (-3 * a ^ 2 - 4) := by
    linear_combination -4 * a ^ 2 * hc_sum + 16 * hc_prod
  have hq_prod : quadChar F (a ^ 2 - 4 * c₁) * quadChar F (a ^ 2 - 4 * c₂) = -1 := by
    rw [← map_mul, hdisc_prod, map_mul, ha_pos, ha_neg, one_mul]
  have hd₁_ne : a ^ 2 - 4 * c₁ ≠ 0 :=
    quadChar_eq_zero_iff.not.mp fun h0 ↦ by rw [h0, zero_mul] at hq_prod; omega
  obtain ⟨c, hc0, hc_diff_ne, hq_c_neg, hq_cinv_pos, hsum_c⟩ :
      ∃ c : F, c ≠ 0 ∧ c - c⁻¹ ≠ 0 ∧ quadChar F (a ^ 2 - 4 * c) = -1 ∧
        quadChar F (a ^ 2 - 4 * c⁻¹) = 1 ∧ c + c⁻¹ = a ^ 2 - 2 := by
    rcases quadChar_dichotomy hd₁_ne with hpos | hneg
    · rw [hpos, one_mul] at hq_prod
      refine ⟨c₂, hc₂_ne, ?_, hq_prod, hc₂_inv ▸ hpos, by rw [hc₂_inv, add_comm]; exact hc_sum⟩
      rw [hc₂_inv, show c₂ - c₁ = -(c₁ - c₂) by ring, hc_diff₁]; exact neg_ne_zero.mpr hu0
    · rw [hneg, neg_one_mul, neg_eq_iff_eq_neg, neg_neg] at hq_prod
      exact ⟨c₁, hc₁_ne, by rw [hc₁_inv, hc_diff₁]; exact hu0, hneg, hc₁_inv ▸ hq_prod,
        hc₁_inv ▸ hc_sum⟩
  set b : F := -16 * (a * (c - c⁻¹))⁻¹
  have hb0 : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h16) (inv_ne_zero (mul_ne_zero ha0 hc_diff_ne))
  have hdiff_b : a * (c - c⁻¹) = -16 * b⁻¹ := by
    dsimp only [b]; rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr h16),
      one_mul]
  exact ⟨b, c, hb0, ha0, hc0, hq_c_neg, hq_cinv_pos, hsum_c, hdiff_b⟩

/-- Canonical equivalence $\mathcal{B} \simeq \mathcal{A}$ over $\mathbb{F}_{p^n}$ ($p \ge 3$)
between `quarticRootTwoSetB (GaloisField p n)` and `quarticParamSetA (GaloisField p n)`, induced
by the depressed quartic factorization $h_b(Y) = (Y^2 + a Y + c)(Y^2 - a Y + c^{-1})$. -/
noncomputable def quarticRootTwoEquivParamA {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    quarticRootTwoSetB (GaloisField p n) ≃ quarticParamSetA (GaloisField p n) := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  refine
    { toFun := fun b ↦
        let hex := exists_isDepressedFactor_of_mem_B hp b.2
        ⟨hex.choose, mem_quarticParamSetA_of_isDepressedFactor hF2 hex.choose_spec.choose_spec⟩
      invFun := fun a ↦
        let hex := exists_isDepressedFactor_of_mem_A hF2 a.2
        ⟨hex.choose, mem_quarticRootTwoSetB_of_isDepressedFactor hF2 hex.choose_spec.choose_spec⟩
      left_inv := fun b ↦ Subtype.ext <| by
        dsimp only
        set hexB := exists_isDepressedFactor_of_mem_B hp b.2
        set hexA := exists_isDepressedFactor_of_mem_A hF2
          (mem_quarticParamSetA_of_isDepressedFactor hF2 hexB.choose_spec.choose_spec)
        exact (isDepressedFactor_unique_right hF2 hexA.choose_spec.choose_spec
          hexB.choose_spec.choose_spec).1
      right_inv := fun a ↦ Subtype.ext <| by
        dsimp only
        set hexA := exists_isDepressedFactor_of_mem_A hF2 a.2
        set hexB := exists_isDepressedFactor_of_mem_B hp
          (mem_quarticRootTwoSetB_of_isDepressedFactor hF2 hexA.choose_spec.choose_spec)
        exact (isDepressedFactor_unique_left hF2 hexB.choose_spec.choose_spec
          hexA.choose_spec.choose_spec).1 }

/-- Factorization specification for `quarticRootTwoEquivParamA`: for every
$b \in \mathcal{B}$, with $a = (\text{equiv } b).1$, there exists a unique
$c \in \mathbb{F}_{p^n}^\times$ satisfying $\eta(a^2 - 4 c) = -1$, $\eta(a^2 - 4 c^{-1}) = 1$,
$c + c^{-1} = a^2 - 2$, $a (c - c^{-1}) = -16 b^{-1}$, and
$h_b(Y) = (Y^2 + a Y + c)(Y^2 - a Y + c^{-1})$. -/
theorem quarticRootTwoEquivParamA_spec {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (b : quarticRootTwoSetB (GaloisField p n)) :
    let a : GaloisField p n := (quarticRootTwoEquivParamA hp b).1
    ∃! c : GaloisField p n,
      c ≠ 0 ∧ quadChar (GaloisField p n) (a ^ 2 - 4 * c) = -1 ∧
        quadChar (GaloisField p n) (a ^ 2 - 4 * c⁻¹) = 1 ∧ c + c⁻¹ = a ^ 2 - 2 ∧
        a * (c - c⁻¹) = -16 * b.1⁻¹ ∧
        depressedQuarticPoly b.1 =
          (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c) *
            (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C c⁻¹) := by
  intro a
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  set hex := exists_isDepressedFactor_of_mem_B hp b.2
  have hf₀ : IsDepressedFactor b.1 a hex.choose_spec.choose := hex.choose_spec.choose_spec
  refine ⟨hex.choose_spec.choose, ⟨hf₀.2.2.1, hf₀.2.2.2.1, hf₀.2.2.2.2.1, hf₀.2.2.2.2.2.1,
    hf₀.2.2.2.2.2.2, poly_eq_of_isDepressedFactor hf₀⟩, fun c ⟨hc0, hqn, hqp, hsum, hdiff, _⟩ ↦ ?_⟩
  exact (isDepressedFactor_unique_left hF2 ⟨b.2.1, hf₀.2.1, hc0, hqn, hqp, hsum, hdiff⟩ hf₀).2

/-- Root-sum characterization of `quarticRootTwoEquivParamA`: if $y_1 \neq y_2$ are the
two distinct roots of `depressedQuarticPoly b.1` in $\mathbb{F}_{p^n}$, then
`quarticRootTwoEquivParamA hp b` evaluates to $y_1 + y_2$. -/
theorem quarticRootTwoEquivParamA_eq_add_roots {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (b : quarticRootTwoSetB (GaloisField p n)) {y₁ y₂ : GaloisField p n} (hne : y₁ ≠ y₂)
    (hy₁ : (depressedQuarticPoly b.1).eval y₁ = 0)
    (hy₂ : (depressedQuarticPoly b.1).eval y₂ = 0) :
    (quarticRootTwoEquivParamA hp b).1 = y₁ + y₂ := by
  set hex := exists_isDepressedFactor_of_mem_B hp b.2
  set a := (quarticRootTwoEquivParamA hp b).1
  have hf : IsDepressedFactor b.1 a hex.choose_spec.choose := hex.choose_spec.choose_spec
  have hq₁ := (eval_depressed_eq_zero_iff_of_isDepressedFactor hf y₁).mp hy₁
  have hq₂ := (eval_depressed_eq_zero_iff_of_isDepressedFactor hf y₂).mp hy₂
  have hfac : (y₁ - y₂) * (y₁ + y₂ - a) = 0 := by linear_combination hq₁ - hq₂
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))).symm

/-- Factorization specification for `(quarticRootTwoEquivParamA hp).symm`: for every
$a \in \mathcal{A}$, with $b = (\text{equiv.symm } a).1$, there exists a unique
$c \in \mathbb{F}_{p^n}^\times$ satisfying $\eta(a^2 - 4 c) = -1$, $\eta(a^2 - 4 c^{-1}) = 1$,
$c + c^{-1} = a^2 - 2$, $a (c - c^{-1}) = -16 b^{-1}$, and
$h_b(Y) = (Y^2 + a Y + c)(Y^2 - a Y + c^{-1})$. -/
theorem quarticRootTwoEquivParamA_symm_spec {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (a : quarticParamSetA (GaloisField p n)) :
    let b : GaloisField p n := ((quarticRootTwoEquivParamA hp).symm a).1
    ∃! c : GaloisField p n,
      c ≠ 0 ∧ quadChar (GaloisField p n) (a.1 ^ 2 - 4 * c) = -1 ∧
        quadChar (GaloisField p n) (a.1 ^ 2 - 4 * c⁻¹) = 1 ∧ c + c⁻¹ = a.1 ^ 2 - 2 ∧
        a.1 * (c - c⁻¹) = -16 * b⁻¹ ∧
        depressedQuarticPoly b =
          (Polynomial.X ^ 2 + Polynomial.C a.1 * Polynomial.X + Polynomial.C c) *
            (Polynomial.X ^ 2 - Polynomial.C a.1 * Polynomial.X + Polynomial.C c⁻¹) := by
  intro b
  set bSub : quarticRootTwoSetB (GaloisField p n) := (quarticRootTwoEquivParamA hp).symm a
  have hb_eq : (quarticRootTwoEquivParamA hp bSub).1 = a.1 :=
    congrArg Subtype.val ((quarticRootTwoEquivParamA hp).apply_symm_apply a)
  simpa only [b, bSub, hb_eq] using quarticRootTwoEquivParamA_spec hp bSub

/-- Negation equivariance (oddness) of `quarticRootTwoEquivParamA`: mapping $-b$ yields
$-a$. -/
theorem quarticRootTwoEquivParamA_neg {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (b : quarticRootTwoSetB (GaloisField p n)) :
    (quarticRootTwoEquivParamA hp ⟨-b.1, neg_mem_quarticRootTwoSetB.mpr b.2⟩).1 =
      -(quarticRootTwoEquivParamA hp b).1 := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  set hex := exists_isDepressedFactor_of_mem_B hp b.2
  set a := (quarticRootTwoEquivParamA hp b).1
  have hf : IsDepressedFactor b.1 a hex.choose_spec.choose := hex.choose_spec.choose_spec
  have hf_neg : IsDepressedFactor (-b.1) (-a) hex.choose_spec.choose :=
    ⟨neg_ne_zero.mpr hf.1, neg_ne_zero.mpr hf.2.1, hf.2.2.1, by rw [neg_sq]; exact hf.2.2.2.1,
      by rw [neg_sq]; exact hf.2.2.2.2.1, by rw [neg_sq]; exact hf.2.2.2.2.2.1,
      by rw [inv_neg]; linear_combination -hf.2.2.2.2.2.2⟩
  set hexNeg := exists_isDepressedFactor_of_mem_B hp (neg_mem_quarticRootTwoSetB.mpr b.2)
  exact (isDepressedFactor_unique_left hF2 hexNeg.choose_spec.choose_spec hf_neg).1

/-- Over $\mathbb{F}_{p^n}$ ($p \ge 3$), the parameter sets $\mathcal{B}$ and $\mathcal{A}$ have
equal cardinality. -/
theorem natCard_quarticRootTwoSetB_eq_paramA {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    Nat.card ↥(quarticRootTwoSetB (GaloisField p n)) =
      Nat.card ↥(quarticParamSetA (GaloisField p n)) :=
  Nat.card_congr (quarticRootTwoEquivParamA hp)

/-- Over any finite field $F$ with $\eta(2) = 1$ and $\eta(-7) = -1$, $1 \in \mathcal{B}$. -/
theorem one_mem_quarticRootTwoSetB {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = -1) : (1 : F) ∈ quarticRootTwoSetB F :=
  mem_quarticRootTwoSetB.mpr
    ⟨one_ne_zero, quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 h7⟩

/-- Over any finite field $F$ with $\eta(2) = 1$ and $\eta(-7) = -1$, $-1 \in \mathcal{B}$. -/
theorem neg_one_mem_quarticRootTwoSetB {F : Type*} [Field F] [Finite F]
    (h2 : quadChar F 2 = 1) (h7 : quadChar F (-7) = -1) : (-1 : F) ∈ quarticRootTwoSetB F :=
  neg_mem_quarticRootTwoSetB.mpr (one_mem_quarticRootTwoSetB h2 h7)

/-- When $\eta(2) = 1$ and $\eta(-7) = -1$ over $\mathbb{F}_{p^n}$ ($p \ge 3$), the parameter
$a \in \mathcal{A}$ corresponding to $1 \in \mathcal{B}$ satisfies $a^2 = 8$. -/
theorem quarticRootTwoEquivParamA_one_sq {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (h2 : quadChar (GaloisField p n) 2 = 1) (h7 : quadChar (GaloisField p n) (-7) = -1) :
    (quarticRootTwoEquivParamA hp ⟨1, one_mem_quarticRootTwoSetB h2 h7⟩).1 ^ 2 = 8 := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  have h2_ne : (2 : GaloisField p n) ≠ 0 := Ring.two_ne_zero hF2
  set b1 : quarticRootTwoSetB (GaloisField p n) := ⟨1, one_mem_quarticRootTwoSetB h2 h7⟩
  set a : GaloisField p n := (quarticRootTwoEquivParamA hp b1).1
  obtain ⟨c, ⟨hc0, _, _, hsum, hdiff, _⟩, _⟩ := quarticRootTwoEquivParamA_spec hp b1
  change c + c⁻¹ = a ^ 2 - 2 at hsum
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hdiff1 : a * (c - c⁻¹) = -16 := by
    change a * (c - c⁻¹) = -16 * b1.1⁻¹ at hdiff
    simpa only [b1, inv_one, mul_one] using hdiff
  have hfac : (a ^ 2 - 8) * (a ^ 4 + 4 * a ^ 2 + 32) = 0 := by
    linear_combination
      (a * (c - c⁻¹) - 16) * hdiff1 - a ^ 2 * (c + c⁻¹ + a ^ 2 - 2) * hsum + 4 * a ^ 2 * hcc
  rcases mul_eq_zero.mp hfac with ha8 | hquart
  · exact sub_eq_zero.mp ha8
  · exfalso
    have hsq7 : ((a ^ 2 + 2) / 2) ^ 2 = -7 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h2_ne)]; linear_combination hquart
    exact (quadChar_neg_one_iff_not_isSquare.mp h7) ⟨(a ^ 2 + 2) / 2, by rw [← sq, hsq7]⟩

/-- When $\eta(2) = 1$ and $\eta(-7) = -1$ over $\mathbb{F}_{p^n}$ ($p \ge 3$), the parameter
$a \in \mathcal{A}$ corresponding to $-1 \in \mathcal{B}$ satisfies $a^2 = 8$. -/
theorem quarticRootTwoEquivParamA_neg_one_sq {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (h2 : quadChar (GaloisField p n) 2 = 1) (h7 : quadChar (GaloisField p n) (-7) = -1) :
    (quarticRootTwoEquivParamA hp ⟨-1, neg_one_mem_quarticRootTwoSetB h2 h7⟩).1 ^ 2 = 8 := by
  rw [quarticRootTwoEquivParamA_neg hp ⟨1, one_mem_quarticRootTwoSetB h2 h7⟩, neg_sq]
  exact quarticRootTwoEquivParamA_one_sq hp h2 h7

/-- When $\eta(2) = 1$ and $\eta(-7) = -1$ over $\mathbb{F}_{p^n}$ ($p \ge 3$), for any square root
$s \in \mathbb{F}_{p^n}$ with $s^2 = 2$, the unordered pair of images of $1$ and $-1$ under
`quarticRootTwoEquivParamA` equals $\{2 s, -2 s\}$. -/
theorem pair_quarticRootTwoEquivParamA_one_neg_one {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (h2 : quadChar (GaloisField p n) 2 = 1) (h7 : quadChar (GaloisField p n) (-7) = -1)
    {s : GaloisField p n} (hs : s ^ 2 = 2) :
    ({(quarticRootTwoEquivParamA hp ⟨1, one_mem_quarticRootTwoSetB h2 h7⟩).1,
        (quarticRootTwoEquivParamA hp ⟨-1, neg_one_mem_quarticRootTwoSetB h2 h7⟩).1} :
        Set (GaloisField p n)) = {2 * s, -(2 * s)} := by
  set b₁ : quarticRootTwoSetB (GaloisField p n) := ⟨1, one_mem_quarticRootTwoSetB h2 h7⟩
  set a₁ := (quarticRootTwoEquivParamA hp b₁).1
  have hneg :
      (quarticRootTwoEquivParamA hp ⟨-1, neg_one_mem_quarticRootTwoSetB h2 h7⟩).1 = -a₁ :=
    quarticRootTwoEquivParamA_neg hp b₁
  have hor₁ : a₁ = 2 * s ∨ a₁ = -(2 * s) :=
    (mul_eq_zero.mp (show (a₁ - 2 * s) * (a₁ + 2 * s) = 0 by
      linear_combination quarticRootTwoEquivParamA_one_sq hp h2 h7 - 4 * hs)).imp
      sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rw [hneg]
  rcases hor₁ with h1 | h1
  · rw [h1]
  · rw [h1, neg_neg, Set.pair_comm]

end EquivalenceBAndA

/-! ### 3. Cardinality of $\mathcal{A}$ and Exact Value of $\omega_2$ -/

section CardinalityAndOmegaTwo

private lemma two_mul_natCard_quarticParamSetA_of_char_three {F : Type*} [Field F] [Finite F]
    [CharP F 3] (hqm1 : quadChar F (-1) = -1) :
    2 * (Nat.card ↥(quarticParamSetA F) : ℤ) = (Nat.card F : ℤ) - 3 := by
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hmem (a : F) : a ∈ quarticParamSetA F ↔ quadChar F (a ^ 2 - 1) = 1 := by
    rw [mem_quarticParamSetA, show a ^ 2 - 4 = a ^ 2 - 1 by linear_combination -h3,
      show -3 * a ^ 2 - 4 = -1 by linear_combination (-a ^ 2 - 1) * h3, hqm1]
    exact and_iff_left rfl
  classical
  let _ := Fintype.ofFinite F
  have h1_ne_m1 : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
  have hpt (a : F) :
      1 + quadChar F (1 * a ^ 2 + 0 * a + (-1)) =
        2 * (if a ∈ quarticParamSetA F then (1 : ℤ) else 0) +
          (if a = 1 then 1 else 0) + (if a = -1 then 1 else 0) := by
    rw [show 1 * a ^ 2 + 0 * a + (-1 : F) = a ^ 2 - 1 by ring]
    rcases eq_or_ne a 1 with rfl | ha1
    · have hnot : (1 : F) ∉ quarticParamSetA F := fun h ↦ by
        have hq := (hmem 1).mp h; rw [one_pow, sub_self, quadChar_zero] at hq; omega
      rw [one_pow, sub_self, quadChar_zero, ite_eq_right hnot, ite_eq_left rfl,
        ite_eq_right h1_ne_m1]; norm_num
    rcases eq_or_ne a (-1) with rfl | ham1
    · have hnot : (-1 : F) ∉ quarticParamSetA F := fun h ↦ by
        have hq := (hmem (-1)).mp h; rw [neg_one_sq, sub_self, quadChar_zero] at hq; omega
      rw [neg_one_sq, sub_self, quadChar_zero, ite_eq_right hnot, ite_eq_right ha1,
        ite_eq_left rfl]; norm_num
    have hnz : a ^ 2 - 1 ≠ 0 := by
      rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr ha1) (fun h ↦ ham1 (eq_neg_of_add_eq_zero_left h))
    rcases quadChar_dichotomy hnz with hpos | hneg
    · rw [hpos, ite_eq_left ((hmem a).mpr hpos), ite_eq_right ha1, ite_eq_right ham1]; norm_num
    · have hnot : a ∉ quarticParamSetA F := fun h ↦ by have hq := (hmem a).mp h; omega
      rw [hneg, ite_eq_right hnot, ite_eq_right ha1, ite_eq_right ham1]; norm_num
  have hsum : (∑ a : F, (1 + quadChar F (1 * a ^ 2 + 0 * a + (-1)))) =
      ∑ a : F, (2 * (if a ∈ quarticParamSetA F then (1 : ℤ) else 0) +
        (if a = 1 then 1 else 0) + (if a = -1 then 1 else 0)) :=
    Finset.sum_congr rfl fun a _ ↦ hpt a
  have hdisc : (0 : F) ^ 2 - 4 * (-1) * 1 ≠ 0 := by
    rw [show (0 : F) ^ 2 - 4 * (-1) * 1 = 1 by linear_combination h3]; exact one_ne_zero
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card, ← finsum_eq_sum_of_fintype,
    finsum_quadChar_quadratic_of_discrim_ne_zero hchar one_ne_zero hdisc, quadChar_one,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.sum_ite_eq', Fintype.sum_ite_eq', Finset.sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card] at hsum
  linarith

/-- Exact cardinality of `quarticParamSetA (GaloisField 3 n)` ($n > 0$): $0$ when $n$ is even and
$(3^n - 3) / 2$ when $n$ is odd. -/
theorem natCard_quarticParamSetA_three {n : ℕ} (hn : 0 < n) :
    Nat.card ↥(quarticParamSetA (GaloisField 3 n)) =
      if Even n then 0 else (3 ^ n - 3) / 2 := by
  have hz : quadChar (ZMod 3) (-1) = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
  have hqm1 : quadChar (GaloisField 3 n) (-1) = (-1 : ℤ) ^ n := by
    simpa only [Int.cast_neg, Int.cast_one, hz] using
      quadChar_intCast_galoisField 3 n (by decide) hn.ne' (-1)
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    rw [hev.neg_one_pow] at hqm1
    have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
    have hempty : IsEmpty ↥(quarticParamSetA (GaloisField 3 n)) := ⟨fun ⟨a, ha⟩ ↦ by
      have hq := (mem_quarticParamSetA.mp ha).2
      rw [show -3 * a ^ 2 - 4 = -1 by linear_combination (-a ^ 2 - 1) * h3] at hq; omega⟩
    exact @Nat.card_of_isEmpty _ hempty
  · simp only [hev, ↓reduceIte]
    rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow] at hqm1
    have h2 := two_mul_natCard_quarticParamSetA_of_char_three hqm1
    rw [GaloisField.card 3 n hn.ne'] at h2
    have h3n_ge : 3 ≤ 3 ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hn
    omega

private lemma four_mul_natCard_quarticParamSetA_of_char {F : Type*} [Field F] [Finite F]
    (hchar2 : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) :
    4 * (Nat.card ↥(quarticParamSetA F) : ℤ) =
      (Nat.card F : ℤ) - 5 - lambdaOneSum F - quadChar F (-3) + 2 * quadChar F (-1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar2
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  have hm3 : (-3 : F) ≠ 0 := neg_ne_zero.mpr h3
  classical
  let _ := Fintype.ofFinite F
  have hpt (a : F) :
      (1 + quadChar F (a ^ 2 - 4)) * (1 - quadChar F (-3 * a ^ 2 - 4)) =
        4 * (if a ∈ quarticParamSetA F then (1 : ℤ) else 0) +
          (1 - quadChar F (-1)) * (if a ^ 2 = 4 then 1 else 0) +
          (1 + quadChar F (-3)) * (if a ^ 2 = -4 * (3 : F)⁻¹ then 1 else 0) := by
    by_cases ha4 : a ^ 2 = 4
    · have hne3 : a ^ 2 ≠ -4 * (3 : F)⁻¹ := by
        rw [ha4]; intro h; exact h16 (by field_simp at h; linear_combination 4 * h)
      have hnotA : a ∉ quarticParamSetA F := fun hA ↦ by
        have hq := (mem_quarticParamSetA.mp hA).1; rw [ha4, sub_self, quadChar_zero] at hq; omega
      have hq2 : quadChar F (-3 * a ^ 2 - 4) = quadChar F (-1) := by
        rw [ha4, show (-3 * (4 : F) - 4) = (-1) * 4 ^ 2 by ring, map_mul, quadChar_sq_one' h4,
          mul_one]
      rw [ite_eq_right hnotA, ite_eq_left ha4, ite_eq_right hne3, hq2, ha4, sub_self, quadChar_zero]
      ring
    by_cases ha3 : a ^ 2 = -4 * (3 : F)⁻¹
    · have h0_2 : -3 * a ^ 2 - 4 = 0 := by rw [ha3]; field_simp; ring
      have hnotA : a ∉ quarticParamSetA F := fun hA ↦ by
        have hq := (mem_quarticParamSetA.mp hA).2; rw [h0_2, quadChar_zero] at hq; omega
      have hq1 : quadChar F (a ^ 2 - 4) = quadChar F (-3) := by
        rw [show a ^ 2 - 4 = (-3) * (4 * (3 : F)⁻¹) ^ 2 by rw [ha3]; field_simp; ring,
          map_mul, quadChar_sq_one' (mul_ne_zero h4 (inv_ne_zero h3)), mul_one]
      rw [ite_eq_right hnotA, ite_eq_right ha4, ite_eq_left ha3, h0_2, quadChar_zero, hq1]; ring
    have hnz1 : a ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr ha4
    have hnz2 : -3 * a ^ 2 - 4 ≠ 0 := fun h0 ↦
      ha3 ((eq_mul_inv_iff_mul_eq₀ h3).mpr (by linear_combination -h0))
    rw [ite_eq_right ha4, ite_eq_right ha3]
    rcases quadChar_dichotomy hnz1 with hq1 | hq1
    · rcases quadChar_dichotomy hnz2 with hq2 | hq2
      · have hnotA : a ∉ quarticParamSetA F := fun hA ↦ by
          have h := (mem_quarticParamSetA.mp hA).2; omega
        rw [ite_eq_right hnotA, hq1, hq2]; norm_num
      · rw [ite_eq_left (mem_quarticParamSetA.mpr ⟨hq1, hq2⟩), hq1, hq2]; norm_num
    · have hnotA : a ∉ quarticParamSetA F := fun hA ↦ by
        have h := (mem_quarticParamSetA.mp hA).1; omega
      rw [ite_eq_right hnotA, hq1]; ring
  have hexp (a : F) :
      (1 + quadChar F (a ^ 2 - 4)) * (1 - quadChar F (-3 * a ^ 2 - 4)) =
        1 + quadChar F (1 * a ^ 2 + 0 * a + (-4)) - quadChar F ((-3) * a ^ 2 + 0 * a + (-4)) -
          quadChar F ((a ^ 2 - 4) * (-3 * a ^ 2 - 4)) := by
    rw [map_mul, show 1 * a ^ 2 + 0 * a + (-4 : F) = a ^ 2 - 4 by ring,
      show (-3 : F) * a ^ 2 + 0 * a + (-4) = -3 * a ^ 2 - 4 by ring]; ring
  have hlhs :
      (∑ a : F, (1 + quadChar F (a ^ 2 - 4)) * (1 - quadChar F (-3 * a ^ 2 - 4))) =
        (Nat.card F : ℤ) - 1 + quadChar F (-3) - lambdaOneSum F := by
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, ← lambdaOneSum_def]
    have hd1 : (0 : F) ^ 2 - 4 * (-4) * 1 ≠ 0 := by
      rw [show (0 : F) ^ 2 - 4 * (-4) * 1 = 16 by ring]; exact h16
    have hd2 : (0 : F) ^ 2 - 4 * (-4) * (-3) ≠ 0 := by
      rw [show (0 : F) ^ 2 - 4 * (-4) * (-3) = (-3) * 16 by ring]; exact mul_ne_zero hm3 h16
    rw [finsum_quadChar_quadratic_of_discrim_ne_zero hchar2 one_ne_zero hd1, quadChar_one,
      finsum_quadChar_quadratic_of_discrim_ne_zero hchar2 hm3 hd2]; ring
  have hrhs :
      (∑ a : F, (1 + quadChar F (a ^ 2 - 4)) * (1 - quadChar F (-3 * a ^ 2 - 4))) =
        4 * (Nat.card ↥(quarticParamSetA F) : ℤ) + 4 -
          2 * quadChar F (-1) + 2 * quadChar F (-3) := by
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hcA : (∑ a : F, if a ∈ quarticParamSetA F then (1 : ℤ) else 0) =
        (Nat.card ↥(quarticParamSetA F) : ℤ) := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc4 : (∑ a : F, if a ^ 2 = (4 : F) then (1 : ℤ) else 0) = 2 := by
      rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        natCard_sq_eq_eq_quadChar_add_one hchar2 4, show (4 : F) = 2 ^ 2 by norm_num,
        quadChar_sq_one' h2]; norm_num
    have hc3 : (∑ a : F, if a ^ 2 = -4 * (3 : F)⁻¹ then (1 : ℤ) else 0) =
        quadChar F (-3) + 1 := by
      rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        natCard_sq_eq_eq_quadChar_add_one hchar2 (-4 * (3 : F)⁻¹),
        show (-4 * (3 : F)⁻¹) = (-3) * (2 * (3 : F)⁻¹) ^ 2 by field_simp; ring,
        map_mul, quadChar_sq_one' (mul_ne_zero h2 (inv_ne_zero h3)), mul_one]
    rw [hcA, hc4, hc3]; linear_combination quadChar_sq_one hm3
  linear_combination hlhs - hrhs

/-- Over $\mathbb{F}_{p^n}$ for any prime $p \ge 5$ and $n > 0$, four times the cardinality of
$\mathcal{A}$ equals $p^n - 5 - \lambda_{1,p^n} - \eta(-3) + 2\eta(-1)$ in $\mathbb{Z}$. -/
theorem four_mul_natCard_quarticParamSetA {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n) :
    4 * (Nat.card ↥(quarticParamSetA (GaloisField p n)) : ℤ) =
      (p : ℤ) ^ n - 5 - lambdaOneSum (GaloisField p n) -
        quadChar (GaloisField p n) (-3) + 2 * quadChar (GaloisField p n) (-1) := by
  have hchar2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  have h3 : (3 : GaloisField p n) ≠ 0 := fun h0 ↦
    absurd (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (GaloisField p n) p 3).mp (by exact_mod_cast h0))) (by omega)
  rw [four_mul_natCard_quarticParamSetA_of_char hchar2 h3, GaloisField.card p n hn.ne',
    Nat.cast_pow]

/-- Rational-valued cardinality formula for `quarticParamSetA (GaloisField p n)` when $p \ge 5$ and
$n > 0$. -/
theorem natCard_quarticParamSetA_rat {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 0 < n) :
    (Nat.card ↥(quarticParamSetA (GaloisField p n)) : ℚ) =
      ((p : ℚ) ^ n - 5 - (lambdaOneSum (GaloisField p n) : ℚ) -
        (quadChar (GaloisField p n) (-3) : ℚ) +
        2 * (quadChar (GaloisField p n) (-1) : ℚ)) / 4 := by
  have h4 := congrArg (Int.cast (R := ℚ)) (four_mul_natCard_quarticParamSetA hp hn)
  push_cast at h4; linarith

/-- The base character-sum quantity
$A = \frac{1}{4}\bigl(p^n - 5 - \lambda_{1,p^n} - \eta(-3) + 2\eta(-1)\bigr) \in \mathbb{Q}$
appearing in the formula for the differential frequency $\omega_2$ of $x \mapsto x^{p^n - 3}$. -/
noncomputable def omegaTwoBase (p n : ℕ) [Fact p.Prime] : ℚ :=
  ((p : ℚ) ^ n - 5 - (lambdaOneSum (GaloisField p n) : ℚ) -
    (quadChar (GaloisField p n) (-3) : ℚ) +
    2 * (quadChar (GaloisField p n) (-1) : ℚ)) / 4

/-- Definitional unfolding of `omegaTwoBase`. -/
theorem omegaTwoBase_def (p n : ℕ) [Fact p.Prime] :
    omegaTwoBase p n =
      ((p : ℚ) ^ n - 5 - (lambdaOneSum (GaloisField p n) : ℚ) -
        (quadChar (GaloisField p n) (-3) : ℚ) +
        2 * (quadChar (GaloisField p n) (-1) : ℚ)) / 4 := by rfl

/-- For primes $p \ge 5$ and $n > 0$, the cardinality of `quarticParamSetA (GaloisField p n)` in
$\mathbb{Q}$ equals `omegaTwoBase p n`. -/
theorem natCard_quarticParamSetA_eq_omegaTwoBase {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hn : 0 < n) :
    (Nat.card ↥(quarticParamSetA (GaloisField p n)) : ℚ) = omegaTwoBase p n := by
  rw [omegaTwoBase_def]; exact natCard_quarticParamSetA_rat hp hn

private lemma diffSpectrumFreq_powerSubThree_two_cast_of_three_lt {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hn : 0 < n) (hp3 : 3 < p ^ n) :
    (diffSpectrumFreq (powerSubThree p n) 2 : ℤ) =
      (Nat.card ↥(quarticParamSetA (GaloisField p n)) : ℤ) +
        if p = 7 ∧ Odd n then 2
        else if quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 then -2
        else 0 := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  have h1_ne_m1 : (1 : GaloisField p n) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hF2).symm
  classical
  let _ := Fintype.ofFinite (GaloisField p n)
  set t1 := quarticAuxRootCount (1 : GaloisField p n)
  set d : ℤ := (if t1 = 1 then 1 else 0) - (if t1 = 2 then 1 else 0)
  have hpt (b : GaloisField p n) :
      (if diffEntry (powerSubThree p n) 1 b = 2 then (1 : ℤ) else 0) =
        (if b ∈ quarticRootTwoSetB (GaloisField p n) then (1 : ℤ) else 0) +
          (if b = 1 then 1 else 0) * d + (if b = -1 then 1 else 0) * d := by
    rcases eq_or_ne b 0 with rfl | hb0
    · have hd0 : diffEntry (powerSubThree p n) 1 0 ≠ 2 := by
        rw [diffEntry_powerSubThree_one_zero hp hn hp3]; decide
      have hb0' : (0 : GaloisField p n) ∉ quarticRootTwoSetB (GaloisField p n) := fun h ↦
        (mem_quarticRootTwoSetB.mp h).1 rfl
      rw [ite_eq_right hd0, ite_eq_right hb0', ite_eq_right zero_ne_one,
        ite_eq_right (neg_ne_zero.mpr one_ne_zero).symm]; norm_num
    rcases eq_or_ne b 1 with rfl | hb1
    · rw [diffEntry_powerSubThree_one_one hp hn hp3, ite_eq_left rfl, ite_eq_right h1_ne_m1]
      have h12 : (1 + quarticAuxRootCount (1 : GaloisField p n) = 2) ↔
          (quarticAuxRootCount (1 : GaloisField p n) = 1) := by omega
      have hmem1 : ((1 : GaloisField p n) ∈ quarticRootTwoSetB (GaloisField p n)) ↔
          (quarticAuxRootCount (1 : GaloisField p n) = 2) :=
        mem_quarticRootTwoSetB.trans (and_iff_right one_ne_zero)
      simp only [d, t1, h12, hmem1]; ring
    rcases eq_or_ne b (-1) with rfl | hbm1
    · rw [diffEntry_powerSubThree_one_neg_one hp hn hp3, quarticAuxRootCount_neg,
        ite_eq_right hb1, ite_eq_left rfl]
      have h12 : (1 + quarticAuxRootCount (1 : GaloisField p n) = 2) ↔
          (quarticAuxRootCount (1 : GaloisField p n) = 1) := by omega
      have hmem1 : ((-1 : GaloisField p n) ∈ quarticRootTwoSetB (GaloisField p n)) ↔
          (quarticAuxRootCount (1 : GaloisField p n) = 2) := by
        rw [mem_quarticRootTwoSetB, quarticAuxRootCount_neg]
        exact and_iff_right (neg_ne_zero.mpr one_ne_zero)
      simp only [d, t1, h12, hmem1]; ring
    · rw [diffEntry_powerSubThree_one_of_ne hn hp3 hb0 hb1 hbm1, ite_eq_right hb1,
        ite_eq_right hbm1]
      have hmem : (b ∈ quarticRootTwoSetB (GaloisField p n)) ↔ (quarticAuxRootCount b = 2) :=
        mem_quarticRootTwoSetB.trans (and_iff_right hb0)
      simp only [hmem, zero_mul, add_zero]
  have hsum :
      (∑ b : GaloisField p n, if diffEntry (powerSubThree p n) 1 b = 2 then (1 : ℤ) else 0) =
        ∑ b : GaloisField p n,
          ((if b ∈ quarticRootTwoSetB (GaloisField p n) then (1 : ℤ) else 0) +
            (if b = 1 then 1 else 0) * d + (if b = -1 then 1 else 0) * d) :=
    Finset.sum_congr rfl fun b _ ↦ hpt b
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Fintype.sum_ite_eq', Fintype.sum_ite_eq', Finset.sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← diffSpectrumFreq_def, Finset.sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, natCard_quarticRootTwoSetB_eq_paramA hp] at hsum
  have hd_val :
      2 * d =
        if p = 7 ∧ Odd n then 2
        else if quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 then -2
        else 0 := by
    dsimp only [d, t1]
    simp only [quarticAuxRootCount_one_eq_one_iff hp hn, quarticAuxRootCount_one_eq_two_iff hp hn]
    by_cases h7o : p = 7 ∧ Odd n
    · have hnot2 :
          ¬ (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1) := by
        rintro ⟨_, hq7⟩; rcases h7o with ⟨rfl, _⟩
        rw [show (-7 : GaloisField 7 n) = 0 by
          rw [neg_eq_zero]; exact CharP.cast_eq_zero (GaloisField 7 n) 7, quadChar_zero] at hq7
        omega
      simp [h7o, hnot2]
    · by_cases h27 : quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 <;>
        simp [h7o, h27]
  linarith

/-- Exact natural-number evaluation of $\omega_2$ in characteristic $3$ ($n > 0$, including
$(p, n) = (3, 1)$): $0$ when $n$ is even and $(3^n - 3) / 2$ when $n$ is odd. -/
theorem diffSpectrumFreq_powerSubThree_two_three {n : ℕ} (hn : 0 < n) :
    diffSpectrumFreq (powerSubThree 3 n) 2 = if Even n then 0 else (3 ^ n - 3) / 2 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · simp only [Nat.succ_eq_add_one, zero_add, show ¬ Even 1 by decide, ↓reduceIte, pow_one,
      Nat.sub_self, Nat.zero_div]
    rw [diffSpectrumFreq_def]
    have hconst : powerSubThree 3 1 = fun _ ↦ (1 : GaloisField 3 1) := by
      funext x; rw [powerSubThree_def]; norm_num
    have hempty : IsEmpty {b : GaloisField 3 1 // diffEntry (powerSubThree 3 1) 1 b = 2} := by
      refine ⟨fun ⟨b, hb⟩ ↦ ?_⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [diffEntry_powerSubThree_three_one_zero] at hb; omega
      · rw [diffEntry_def, hconst] at hb
        have he : IsEmpty {x : GaloisField 3 1 //
            discreteDeriv (fun _ : GaloisField 3 1 ↦ 1) 1 x = b} :=
          ⟨fun ⟨x, hx⟩ ↦ hb0 (by simpa using hx.symm)⟩
        rw [@Nat.card_of_isEmpty _ he] at hb; omega
    exact @Nat.card_of_isEmpty _ hempty
  · have hp3 : 3 < 3 ^ n :=
      lt_of_lt_of_le (by decide : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hn2)
    have hcast := diffSpectrumFreq_powerSubThree_two_cast_of_three_lt (by decide : 3 ≤ 3) hn hp3
    have hnot7 : ¬ (3 = 7 ∧ Odd n) := fun ⟨h, _⟩ ↦ by omega
    have hnot27 : ¬ (quadChar (GaloisField 3 n) 2 = 1 ∧ quadChar (GaloisField 3 n) (-7) = -1) := by
      rintro ⟨_, h7⟩
      have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
      rw [show (-7 : GaloisField 3 n) = 2 by linear_combination -3 * h3] at h7; omega
    simp only [hnot7, hnot27, ↓reduceIte, add_zero] at hcast
    exact Nat.cast_injective (R := ℤ) (hcast.trans (congrArg Nat.cast
      (natCard_quarticParamSetA_three hn)))

/-- Integer formulation of $\omega_2$ over $\mathbb{F}_{p^n}$ for all primes $p \ge 3$ and $n > 0$
(including $(p, n) = (3, 1)$). -/
theorem four_mul_diffSpectrumFreq_powerSubThree_two {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    4 * (diffSpectrumFreq (powerSubThree p n) 2 : ℤ) =
      if p = 3 ∧ Even n then 0
      else if p = 3 ∧ Odd n then 2 * ((3 : ℤ) ^ n - 3)
      else if p = 7 ∧ Odd n then
        (p : ℤ) ^ n + 3 - lambdaOneSum (GaloisField p n) -
          quadChar (GaloisField p n) (-3) + 2 * quadChar (GaloisField p n) (-1)
      else if quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 then
        (p : ℤ) ^ n - 13 - lambdaOneSum (GaloisField p n) -
          quadChar (GaloisField p n) (-3) + 2 * quadChar (GaloisField p n) (-1)
      else
        (p : ℤ) ^ n - 5 - lambdaOneSum (GaloisField p n) -
          quadChar (GaloisField p n) (-3) + 2 * quadChar (GaloisField p n) (-1) := by
  rcases eq_or_ne p 3 with rfl | hp_ne3
  · rw [diffSpectrumFreq_powerSubThree_two_three hn]
    by_cases hev : Even n
    · simp [hev]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      have h3n_ge : 3 ≤ 3 ^ n := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hn
      have hdiv : 2 * ((3 ^ n - 3) / 2) = 3 ^ n - 3 := by
        rcases (by decide : Odd 3).pow (n := n) with ⟨k, hk⟩; omega
      simp only [true_and, hev, hodd, ↓reduceIte]
      zify [h3n_ge] at hdiv ⊢; linarith
  · have hp4 : p ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ (Fact.out : p.Prime))
    have hp5 : 5 ≤ p := by omega
    have hp3 : 3 < p ^ n := lt_of_lt_of_le (by omega : 3 < p) (Nat.le_self_pow hn.ne' p)
    have hcast := diffSpectrumFreq_powerSubThree_two_cast_of_three_lt hp hn hp3
    have h4A := four_mul_natCard_quarticParamSetA hp5 hn
    simp only [hp_ne3, false_and, ↓reduceIte]
    split_ifs at hcast ⊢ <;> linarith

/-- Unconditional five-branch evaluation of $\omega_2 = \mathrm{diffSpectrumFreq}(F, 2)$ in
$\mathbb{Q}$ for $F(x) = x^{p^n - 3}$ over $\mathbb{F}_{p^n}$ for all primes $p \ge 3$ and $n > 0$
(including $(p, n) = (3, 1)$). -/
theorem diffSpectrumFreq_powerSubThree_two_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) =
      if p = 3 ∧ Even n then 0
      else if p = 3 ∧ Odd n then ((3 : ℚ) ^ n - 3) / 2
      else if p = 7 ∧ Odd n then omegaTwoBase p n + 2
      else if quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 then
        omegaTwoBase p n - 2
      else omegaTwoBase p n := by
  have h4 := congrArg (Int.cast (R := ℚ)) (four_mul_diffSpectrumFreq_powerSubThree_two hp hn)
  push_cast at h4; rw [omegaTwoBase_def]; split_ifs at h4 ⊢ <;> linarith

end CardinalityAndOmegaTwo

/-! ### 4. Concrete Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Primality witness `Fact (Nat.Prime 17)` scoped to the $\mathbb{F}_{17}$ witness. -/
local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- On $\mathbb{F}_{17}$, $\eta(2) = 1$ and $\eta(-7) = -1$, so $\pm 1 \in \mathcal{B}$ and their
images under `quarticRootTwoEquivParamA` equal $\{12, 5\}$. -/
theorem pair_quarticRootTwoEquivParamA_seventeen_one :
    ∃ (h2 : quadChar (GaloisField 17 1) 2 = 1) (h7 : quadChar (GaloisField 17 1) (-7) = -1),
      ({(quarticRootTwoEquivParamA (by decide : 3 ≤ 17)
            ⟨1, one_mem_quarticRootTwoSetB h2 h7⟩).1,
          (quarticRootTwoEquivParamA (by decide : 3 ≤ 17)
            ⟨-1, neg_one_mem_quarticRootTwoSetB h2 h7⟩).1} :
          Set (GaloisField 17 1)) = {12, 5} := by
  have h17 : (17 : GaloisField 17 1) = 0 := CharP.cast_eq_zero (GaloisField 17 1) 17
  have hs : (6 : GaloisField 17 1) ^ 2 = 2 := by linear_combination 2 * h17
  have h6_ne : (6 : GaloisField 17 1) ≠ 0 := fun h0 ↦
    (by decide : ¬ ((17 : ℕ) ∣ 6))
      ((CharP.cast_eq_zero_iff (GaloisField 17 1) 17 6).mp (by exact_mod_cast h0))
  have h2 : quadChar (GaloisField 17 1) 2 = 1 := by rw [← hs]; exact quadChar_sq_one' h6_ne
  have h7z : quadChar (ZMod 17) (-7) = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
  have h7 : quadChar (GaloisField 17 1) (-7) = -1 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, h7z, pow_one] using
      quadChar_intCast_galoisField 17 1 (by decide) one_ne_zero (-7)
  refine ⟨h2, h7, ?_⟩
  rw [pair_quarticRootTwoEquivParamA_one_neg_one (by decide : 3 ≤ 17) h2 h7 hs,
    show (2 : GaloisField 17 1) * 6 = 12 by norm_num,
    show -(12 : GaloisField 17 1) = 5 by linear_combination -h17]

/-- Concrete evaluation on $\mathbb{F}_7$ ($p = 7, n = 1$, the $A + 2$ branch):
$\omega_2(x \mapsto x^4) = 2$. -/
theorem diffSpectrumFreq_powerSubThree_seven_one_two :
    diffSpectrumFreq (powerSubThree 7 1) 2 = 2 := by
  have h4 := four_mul_diffSpectrumFreq_powerSubThree_two (p := 7) (n := 1) (by decide) (by decide)
  rw [ite_eq_right (by decide : ¬ (7 = 3 ∧ Even 1)),
    ite_eq_right (by decide : ¬ (7 = 3 ∧ Odd 1)), ite_eq_left ⟨rfl, odd_one⟩] at h4
  have hchar : ringChar (GaloisField 7 1) ≠ 2 := by rw [ringChar.eq (GaloisField 7 1) 7]; decide
  have h7 : (7 : GaloisField 7 1) = 0 := CharP.cast_eq_zero (GaloisField 7 1) 7
  have hq3 : quadChar (GaloisField 7 1) (-3) = 1 := by
    rw [show (-3 : GaloisField 7 1) = 2 ^ 2 by linear_combination -h7]
    exact quadChar_sq_one' (Ring.two_ne_zero hchar)
  have hqm1_z : quadChar (ZMod 7) (-1) = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
  have hqm1 : quadChar (GaloisField 7 1) (-1) = -1 := by
    simpa only [Int.cast_neg, Int.cast_one, hqm1_z, pow_one] using
      quadChar_intCast_galoisField 7 1 (by decide) one_ne_zero (-1)
  have hgam : gammaSum (GaloisField 7 1) = 0 := by
    simpa using gammaSum_galoisField_seven (n := 1) (by decide : 0 < 1)
  have hlam : lambdaOneSum (GaloisField 7 1) = -1 := by
    rw [lambdaOneSum_eq_gammaSum_sub hchar, hgam, hq3]; norm_num
  rw [hlam, hq3, hqm1] at h4; omega

/-- Concrete evaluation on $\mathbb{F}_{3^3}$ ($p = 3, n = 3$ odd):
$\omega_2(x \mapsto x^{24}) = 12$. -/
theorem diffSpectrumFreq_powerSubThree_three_three_two :
    diffSpectrumFreq (powerSubThree 3 3) 2 = 12 := by
  rw [diffSpectrumFreq_powerSubThree_two_three (by decide : 0 < 3)]
  simp [show ¬ Even 3 by decide]

end ConcreteWitnesses

end Papers.arxiv_2108_03088
