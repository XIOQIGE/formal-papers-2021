module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.HigherDerivation
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Matrix Arc Polynomial Rings, Minor Generators, and Determinantal Arc Ideals

Foundational algebraic structures for standard monomial theory on arc spaces of determinantal
varieties over $\mathbb{Z}$ and arbitrary commutative rings:

1. **Matrix arc polynomial rings and normalized higher derivations**:
   the polynomial ring $\mathfrak{R}^{p,q}_R = R[x^{(k)}_{ij}]$ (`ArcMatPoly`, integral
   specialization `ArcMatRing`), the derivation $\partial(x^{(k)}_{ij}) = (k + 1) x^{(k+1)}_{ij}$
   (`arcPartial`), the normalized Hasse–Schmidt higher derivation
   $\bar\partial^l(x^{(k)}_{ij}) = \binom{k+l}{l} x^{(k+l)}_{ij}$ (`arcBPartial`), its Leibniz
   rule and rational $\frac{1}{l!}\partial^l$ bridge, and the explicit expansion of
   $\bar\partial^n B$ for an $h$-minor $B$ (`minorPoly`, `arcBPartial_minorPoly`).
2. **Minor generator sequences, signed derivatives, determinantal arc ideals, and element
   sequences**:
   minor derivative sequences $\mathcal{J}$ (`ArcMinorSeq`), determinantal arc ideals
   $\mathfrak{R}[h]$ (`arcMinorIdeal`) and quotients $\mathfrak{R}_h = \mathfrak{R} /
   \mathfrak{R}[h+1]$ (`ArcDetQuotient`, `IntArcDetQuotient`), Laplace-expansion antitonicity
   $\mathfrak{R}[h_2] \subseteq \mathfrak{R}[h_1]$ for $h_1 \le h_2$, vanishing for
   $h > \min(p, q)$, signed permutation covariance of minor derivatives, and element sequences
   $\mathcal{E}$ (`ArcElemSeq`) with norm $\|E\|$ (`ArcElemSeq.norm`), fibers $\mathcal{E}(J)$,
   and truncations $E(s)$ (`ArcElemSeq.trunc`).

## Main declarations

- `Papers.arxiv_2108_06864.ArcMatVar`, `Papers.arxiv_2108_06864.ArcMatPoly`,
  `Papers.arxiv_2108_06864.ArcMatRing`, `Papers.arxiv_2108_06864.arcX`,
  `Papers.arxiv_2108_06864.arcPartial`, `Papers.arxiv_2108_06864.arcBPartial`,
  `Papers.arxiv_2108_06864.arcBPartial_mul`,
  `Papers.arxiv_2108_06864.inv_factorial_smul_iterate_arcPartial_map_rat`
- `Papers.arxiv_2108_06864.minorPoly`, `Papers.arxiv_2108_06864.arcBPartial_minorPoly`
- `Papers.arxiv_2108_06864.ArcMinorSeq`, `Papers.arxiv_2108_06864.ArcMinorSeq.eval`,
  `Papers.arxiv_2108_06864.arcMinorIdeal`, `Papers.arxiv_2108_06864.ArcDetQuotient`,
  `Papers.arxiv_2108_06864.IntArcDetQuotient`
- `Papers.arxiv_2108_06864.ArcElemSeq`, `Papers.arxiv_2108_06864.ArcElemSeq.norm`,
  `Papers.arxiv_2108_06864.ArcElemSeq.trunc`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013):
  - Section 2 ("Standard monomials", Proposition 2.1, Proposition 2.2): `ArcMatVar`,
    `ArcMatPoly`, `ArcMatRing`, `arcX`, `arcPartial`, `arcBPartial`, `arcBPartial_mul`,
    `inv_factorial_smul_iterate_arcPartial_map_rat`, `minorPoly`, `arcBPartial_minorPoly`.
  - Section 2 ("Generators" and "Relations", signed minor relations, $\mathfrak{R}[h]$,
    $\mathfrak{R}_h$): `ArcMinorSeq`, `ArcMinorSeq.eval`, `arcMinorIdeal`,
    `arcMinorIdeal_eq_span_eval`, `arcMinorIdeal_antitone`, `arcMinorIdeal_eq_bot_of_min_lt`,
    `ArcDetQuotient`, `IntArcDetQuotient`, `arcBPartial_minorPoly_eq_zero_of_duplicate`,
    `arcBPartial_minorPoly_comp_perm`, `ArcElemSeq`, `ArcElemSeq.norm`, `ArcElemSeq.trunc`.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix

/-! ### 1. Matrix arc polynomial ring, derivations, and minor derivative expansion -/

/-- Variable index `(i, j, k)` for $x^{(k)}_{ij}$ on the arc space of $p \times q$ matrices. -/
abbrev ArcMatVar (p q : ℕ) : Type := Fin p × Fin q × ℕ

/-- Polynomial ring $R[x^{(k)}_{ij} \mid i < p,\, j < q,\, k \ge 0]$ over a commutative ring $R$. -/
abbrev ArcMatPoly (R : Type*) [CommRing R] (p q : ℕ) : Type _ :=
  MvPolynomial (ArcMatVar p q) R

/-- Integral matrix arc polynomial ring $\mathfrak{R} = \mathfrak{R}^{p,q} =
\mathbb{Z}[x^{(k)}_{ij}]$. -/
abbrev ArcMatRing (p q : ℕ) : Type := ArcMatPoly ℤ p q

section ArcDerivations

/-- Coordinate generator $x^{(k)}_{ij} \in R[x^{(k)}_{ij}]$. -/
noncomputable def arcX {R : Type*} [CommRing R] {p q : ℕ} (i : Fin p) (j : Fin q) (k : ℕ) :
    ArcMatPoly R p q :=
  MvPolynomial.X (i, j, k)

/-- Definitional unfolding of `arcX`. -/
theorem arcX_def {R : Type*} [CommRing R] {p q : ℕ} (i : Fin p) (j : Fin q) (k : ℕ) :
    arcX (R := R) i j k = MvPolynomial.X (i, j, k) := rfl

@[simp, grind =]
theorem map_arcX {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ} (f : R →+* S)
    (i : Fin p) (j : Fin q) (k : ℕ) :
    MvPolynomial.map f (arcX (R := R) i j k) = arcX (R := S) i j k :=
  MvPolynomial.map_X f (i, j, k)

@[simp, grind =]
theorem aeval_arcX {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A] {p q : ℕ}
    (g : ArcMatVar p q → A) (i : Fin p) (j : Fin q) (k : ℕ) :
    MvPolynomial.aeval g (arcX (R := R) i j k) = g (i, j, k) :=
  MvPolynomial.aeval_X g (i, j, k)

/-- The canonical $R$-derivation $\partial$ on $R[x^{(k)}_{ij}]$ sending
$x^{(k)}_{ij} \mapsto (k + 1) x^{(k+1)}_{ij}$. -/
noncomputable def arcPartial (R : Type*) [CommRing R] (p q : ℕ) :
    Derivation R (ArcMatPoly R p q) (ArcMatPoly R p q) :=
  MvPolynomial.mkDerivation R fun v ↦ ((v.2.2 + 1 : ℕ) : R) • arcX v.1 v.2.1 (v.2.2 + 1)

/-- Definitional unfolding of `arcPartial`. -/
theorem arcPartial_def (R : Type*) [CommRing R] (p q : ℕ) :
    arcPartial R p q =
      MvPolynomial.mkDerivation R fun v ↦ ((v.2.2 + 1 : ℕ) : R) • arcX v.1 v.2.1 (v.2.2 + 1) :=
  rfl

@[simp, grind =]
theorem arcPartial_arcX (R : Type*) [CommRing R] {p q : ℕ} (i : Fin p) (j : Fin q) (k : ℕ) :
    arcPartial R p q (arcX i j k) = ((k + 1 : ℕ) : R) • arcX i j (k + 1) :=
  MvPolynomial.mkDerivation_X _ _ (i, j, k)

private lemma factorial_mul_choose_step (k l : ℕ) :
    l.factorial * (k + l).choose l * (k + l + 1) =
      (l + 1).factorial * (k + l + 1).choose (l + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (l + 1) k)
  rw [Nat.add_sub_cancel_right] at h1
  rw [Nat.add_sub_cancel_right, ← Nat.add_assoc] at h2
  calc
    l.factorial * (k + l).choose l * (k + l + 1) * k.factorial
      = ((k + l).choose l * l.factorial * k.factorial) * (k + l + 1) := by ring
    _ = (k + l).factorial * (k + l + 1) := by rw [h1]
    _ = (k + l + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    _ = (l + 1).factorial * (k + l + 1).choose (l + 1) * k.factorial := by
      rw [← h2]; ring

/-- Action of $\partial^l$ on a generator:
$\partial^l(x^{(k)}_{ij}) = l! \binom{k+l}{l} x^{(k+l)}_{ij}$. -/
theorem iterate_arcPartial_arcX (R : Type*) [CommRing R] {p q : ℕ}
    (l : ℕ) (i : Fin p) (j : Fin q) (k : ℕ) :
    (arcPartial R p q)^[l] (arcX i j k) =
      ((l.factorial * (k + l).choose l : ℕ) : R) • arcX i j (k + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, arcPartial_arcX, smul_smul,
      ← Nat.cast_mul, factorial_mul_choose_step, Nat.add_assoc]

/-- `arcPartial` commutes with coefficient ring homomorphisms `f : R →+* S`. -/
theorem map_arcPartial {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ} (f : R →+* S)
    (a : ArcMatPoly R p q) :
    MvPolynomial.map f (arcPartial R p q a) = arcPartial S p q (MvPolynomial.map f a) := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R (ArcMatPoly R p q) r from rfl,
      Derivation.map_algebraMap, map_zero, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    change MvPolynomial.map f (arcPartial R p q (g * arcX i j k)) =
      arcPartial S p q (MvPolynomial.map f (g * arcX i j k))
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih,
      arcPartial_arcX, Nat.cast_smul_eq_nsmul, map_nsmul, map_arcX, map_arcX]
    rw [map_mul, map_arcX, Derivation.leibniz, arcPartial_arcX, Nat.cast_smul_eq_nsmul,
      smul_eq_mul, smul_eq_mul]

/-- Power-series Taylor coaction $x^{(k)}_{ij} \mapsto \sum_{l \ge 0} \binom{k+l}{l} x^{(k+l)}_{ij}
t^l$ underlying `arcBPartial`. -/
noncomputable def arcTaylorHom (R : Type*) [CommRing R] (p q : ℕ) :
    ArcMatPoly R p q →ₐ[R] PowerSeries (ArcMatPoly R p q) :=
  MvPolynomial.aeval fun v : ArcMatVar p q ↦
    PowerSeries.mk fun l ↦ (v.2.2 + l).choose l • arcX v.1 v.2.1 (v.2.2 + l)

/-- The normalized Hasse–Schmidt higher derivation $\bar\partial = (\bar\partial^l)_{l \ge 0}$ on
$R[x^{(k)}_{ij}]$, sending $x^{(k)}_{ij} \mapsto \binom{k+l}{l} x^{(k+l)}_{ij}$. -/
noncomputable def arcBPartial (R : Type*) [CommRing R] (p q : ℕ) :
    Algebra.HigherDerivation R (ArcMatPoly R p q) where
  toFun l := ((PowerSeries.coeff l).restrictScalars R).comp (arcTaylorHom R p q).toLinearMap
  map_one' l := by simp [PowerSeries.coeff_one]
  leibniz' l a b := by simp [PowerSeries.coeff_mul]

@[simp, grind =]
theorem arcBPartial_arcX (R : Type*) [CommRing R] {p q : ℕ} (l : ℕ)
    (i : Fin p) (j : Fin q) (k : ℕ) :
    arcBPartial R p q l (arcX i j k) = (k + l).choose l • arcX i j (k + l) := by
  simp [arcBPartial, arcTaylorHom, arcX]

private lemma higherDerivation_mvPolynomial_ext {R σ : Type*} [CommRing R]
    {D₁ D₂ : Algebra.HigherDerivation R (MvPolynomial σ R)}
    (hX : ∀ (l : ℕ) (v : σ), D₁ l (MvPolynomial.X v) = D₂ l (MvPolynomial.X v)) : D₁ = D₂ := by
  refine Algebra.HigherDerivation.ext_apply fun l a ↦ ?_
  induction a using MvPolynomial.induction_on generalizing l with
  | C r => rw [← MvPolynomial.algebraMap_eq, D₁.apply_algebraMap, D₂.apply_algebraMap]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ l, ih₂ l]
  | mul_X g v ih =>
    rw [D₁.apply_mul, D₂.apply_mul]
    exact Finset.sum_congr rfl fun ij _ ↦ by rw [ih ij.1, hX ij.2 v]

/-- The higher derivation `arcBPartial` is normalized ($\bar\partial^0 = \mathrm{id}$). -/
theorem isNormalized_arcBPartial (R : Type*) [CommRing R] (p q : ℕ) :
    (arcBPartial R p q).IsNormalized := by
  rw [Algebra.HigherDerivation.isNormalized_iff]
  refine LinearMap.ext fun a ↦ ?_
  induction a using MvPolynomial.induction_on with
  | C r =>
    change arcBPartial R p q 0 (algebraMap R _ r) = algebraMap R _ r
    rw [(arcBPartial R p q).apply_zero_algebraMap]
  | add g₁ g₂ ih₁ ih₂ =>
    change arcBPartial R p q 0 (g₁ + g₂) = g₁ + g₂
    rw [map_add, ih₁, ih₂, LinearMap.id_apply, LinearMap.id_apply]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    change arcBPartial R p q 0 (g * arcX i j k) = g * arcX i j k
    rw [Algebra.HigherDerivation.apply_zero_mul, arcBPartial_arcX, ih]; simp

@[simp, grind =]
theorem arcBPartial_zero (R : Type*) [CommRing R] {p q : ℕ} (a : ArcMatPoly R p q) :
    arcBPartial R p q 0 a = a :=
  (isNormalized_arcBPartial R p q).apply_zero a

/-- Degree-1 evaluation of `arcBPartial` agrees with the ordinary derivation `arcPartial`. -/
@[simp, grind =]
theorem arcBPartial_one_eq_arcPartial (R : Type*) [CommRing R] {p q : ℕ} (a : ArcMatPoly R p q) :
    arcBPartial R p q 1 a = arcPartial R p q a := by
  have hder : (isNormalized_arcBPartial R p q).toDerivation = arcPartial R p q := by
    apply MvPolynomial.derivation_ext; rintro ⟨i, j, k⟩
    change arcBPartial R p q 1 (arcX i j k) = arcPartial R p q (arcX i j k)
    rw [arcBPartial_arcX, arcPartial_arcX, Nat.choose_one_right, Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun hder a

/-- `arcBPartial` commutes with any ring homomorphism `f : R →+* S` on coefficients. -/
theorem map_arcBPartial {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ} (f : R →+* S)
    (l : ℕ) (a : ArcMatPoly R p q) :
    MvPolynomial.map f (arcBPartial R p q l a) = arcBPartial S p q l (MvPolynomial.map f a) := by
  induction a using MvPolynomial.induction_on generalizing l with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R (ArcMatPoly R p q) r from rfl,
      (arcBPartial R p q).apply_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      show MvPolynomial.C (f r) = algebraMap S (ArcMatPoly S p q) (f r) from rfl,
      (arcBPartial S p q).apply_algebraMap]
    split_ifs <;> simp [MvPolynomial.algebraMap_eq]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ l, ih₂ l]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    change MvPolynomial.map f (arcBPartial R p q l (g * arcX i j k)) =
      arcBPartial S p q l (MvPolynomial.map f (g * arcX i j k))
    rw [(arcBPartial R p q).apply_mul, map_sum, map_mul, map_arcX,
      (arcBPartial S p q).apply_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [map_mul, ih ij.1, arcBPartial_arcX, arcBPartial_arcX, map_nsmul, map_arcX]

/-- Range-indexed Leibniz formula $\bar\partial^l(ab) = \sum_{i=0}^l \bar\partial^i a \,
\bar\partial^{l-i} b$ on `ArcMatPoly R p q`. -/
theorem arcBPartial_mul {R : Type*} [CommRing R] {p q : ℕ} (l : ℕ) (a b : ArcMatPoly R p q) :
    arcBPartial R p q l (a * b) =
      ∑ i ∈ Finset.range (l + 1), arcBPartial R p q i a * arcBPartial R p q (l - i) b :=
  (arcBPartial R p q).apply_mul_eq_sum_range l a b

/-- Over $\mathbb{Q}$, `arcBPartial ℚ p q` coincides with $\exp(\partial) =
(\frac{1}{l!}\partial^l)_{l \ge 0}$. -/
theorem arcBPartial_rat_eq_exp (p q : ℕ) :
    arcBPartial ℚ p q = Algebra.HigherDerivation.exp (arcPartial ℚ p q) := by
  apply higherDerivation_mvPolynomial_ext; rintro l ⟨i, j, k⟩
  rw [← arcX_def, arcBPartial_arcX, Algebra.HigherDerivation.exp_apply, iterate_arcPartial_arcX,
    show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, RingHom.id_apply, smul_smul, Nat.cast_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero l), Nat.cast_smul_eq_nsmul]

/-- Rational $\frac{1}{l!}\partial^l$ integrality bridge: under $\mathfrak{R} \hookrightarrow
\mathbb{Q}[x^{(k)}_{ij}]$, $\frac{1}{l!}\partial^l(a)$ equals the image of $\bar\partial^l(a) \in
\mathfrak{R}$. -/
theorem inv_factorial_smul_iterate_arcPartial_map_rat {p q : ℕ} (a : ArcMatRing p q) (l : ℕ) :
    ((l.factorial : ℚ)⁻¹) • ((arcPartial ℚ p q)^[l] (MvPolynomial.map (Int.castRingHom ℚ) a)) =
      MvPolynomial.map (Int.castRingHom ℚ) (arcBPartial ℤ p q l a) := by
  rw [map_arcBPartial, arcBPartial_rat_eq_exp, Algebra.HigherDerivation.exp_apply,
    show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, RingHom.id_apply]

/-- Over any commutative ring $R$, `arcBPartial R p q` is iterative:
$\bar\partial^i(\bar\partial^j a) = \binom{i+j}{i} \bar\partial^{i+j} a$. -/
theorem isIterative_arcBPartial (R : Type*) [CommRing R] (p q : ℕ) :
    (arcBPartial R p q).IsIterative := by
  have hInt : (arcBPartial ℤ p q).IsIterative := by
    rw [Algebra.HigherDerivation.isIterative_iff]; intro i j a
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_arcBPartial, map_arcBPartial, map_nsmul, map_arcBPartial, arcBPartial_rat_eq_exp]
    exact (Algebra.HigherDerivation.isIterative_exp (arcPartial ℚ p q)) i j _
  rw [Algebra.HigherDerivation.isIterative_iff]; intro i j a
  induction a using MvPolynomial.induction_on' with
  | monomial m r =>
    have hm : MvPolynomial.monomial m r =
        r • MvPolynomial.map (Int.castRingHom R) (MvPolynomial.monomial m (1 : ℤ)) := by
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, map_smul, map_smul, ← map_arcBPartial, ← map_arcBPartial, ← map_arcBPartial,
      hInt i j _, map_nsmul, smul_comm]
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]

/-- Universal higher-derivation lift from $R[x^{(k)}_{ij}]$ to any commutative $R$-algebra $B$
equipped with a higher derivation $D$: $x^{(k)}_{ij} \mapsto D_k(g_{ij})$. -/
noncomputable def arcLiftAlgHom {R B : Type*} [CommRing R] [CommSemiring B] [Algebra R B]
    {p q : ℕ} (D : Algebra.HigherDerivation R B) (g : Fin p → Fin q → B) :
    ArcMatPoly R p q →ₐ[R] B :=
  MvPolynomial.aeval fun v : ArcMatVar p q ↦ D v.2.2 (g v.1 v.2.1)

@[simp, grind =]
theorem arcLiftAlgHom_arcX {R B : Type*} [CommRing R] [CommSemiring B] [Algebra R B]
    {p q : ℕ} (D : Algebra.HigherDerivation R B) (g : Fin p → Fin q → B)
    (i : Fin p) (j : Fin q) (k : ℕ) :
    arcLiftAlgHom D g (arcX i j k) = D k (g i j) :=
  MvPolynomial.aeval_X _ (i, j, k)

/-- If $D$ is iterative on $B$, then `arcLiftAlgHom D g` intertwines `arcBPartial R p q l` with
`D l`. -/
theorem arcLiftAlgHom_arcBPartial {R B : Type*} [CommRing R] [CommSemiring B] [Algebra R B]
    {p q : ℕ} {D : Algebra.HigherDerivation R B} (hIter : D.IsIterative)
    (g : Fin p → Fin q → B) (l : ℕ) (a : ArcMatPoly R p q) :
    arcLiftAlgHom D g (arcBPartial R p q l a) = D l (arcLiftAlgHom D g a) := by
  induction a using MvPolynomial.induction_on generalizing l with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, (arcBPartial R p q).apply_algebraMap, AlgHom.commutes,
      D.apply_algebraMap]
    split_ifs <;> simp
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ l, ih₂ l]
  | mul_X g₁ v ih =>
    rcases v with ⟨i, j, k⟩
    change arcLiftAlgHom D g (arcBPartial R p q l (g₁ * arcX i j k)) =
      D l (arcLiftAlgHom D g (g₁ * arcX i j k))
    rw [(arcBPartial R p q).apply_mul, map_sum, map_mul, D.apply_mul]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [map_mul, ih mn.1, arcBPartial_arcX, map_nsmul, arcLiftAlgHom_arcX, arcLiftAlgHom_arcX,
      hIter mn.2 k (g i j), Nat.add_comm k mn.2]

/-- Base $h$-minor polynomial $\det(x^{(0)}_{u_a, v_b})_{a, b \in \mathrm{Fin}\,h}$. -/
noncomputable def minorPoly {R : Type*} [CommRing R] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) : ArcMatPoly R p q :=
  Matrix.det (Matrix.of fun a b : Fin h ↦ arcX (u a) (v b) 0)

/-- Definitional unfolding of `minorPoly`. -/
theorem minorPoly_def {R : Type*} [CommRing R] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) :
    minorPoly (R := R) u v = Matrix.det (Matrix.of fun a b : Fin h ↦ arcX (u a) (v b) 0) :=
  rfl

@[simp, grind =]
theorem map_minorPoly {R S : Type*} [CommRing R] [CommRing S] {p q h : ℕ} (f : R →+* S)
    (u : Fin h → Fin p) (v : Fin h → Fin q) :
    MvPolynomial.map f (minorPoly (R := R) u v) = minorPoly (R := S) u v := by
  rw [minorPoly, RingHom.map_det]; congr 1; ext a b; simp

/-- Explicit expansion of $\bar\partial^n B$ for an $h$-minor $B$:
$\bar\partial^n B = \sum_{n_0 + \dots + n_{h-1} = n} \sum_{\sigma \in S_h} \mathrm{sign}(\sigma)
\prod_{a < h} x^{(n_a)}_{u_a, v_{\sigma(a)}}$. -/
theorem arcBPartial_minorPoly {R : Type*} [CommRing R] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) (n : ℕ) :
    arcBPartial R p q n (minorPoly (R := R) u v) =
      ∑ ns ∈ Finset.piAntidiag Finset.univ n,
        ∑ σ : Equiv.Perm (Fin h),
          Equiv.Perm.sign σ • ∏ a : Fin h, arcX (u a) (v (σ a)) (ns a) := by
  rw [minorPoly, ← Matrix.det_transpose, Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin h),
      arcBPartial R p q n (Equiv.Perm.sign σ •
        ∏ a : Fin h, (Matrix.of fun a b : Fin h ↦ arcX (R := R) (u a) (v b) 0)ᵀ (σ a) a) =
        ∑ ns ∈ Finset.piAntidiag Finset.univ n,
          Equiv.Perm.sign σ • ∏ a : Fin h, arcX (R := R) (u a) (v (σ a)) (ns a) := fun σ ↦ by
    rw [Units.smul_def, map_zsmul, (arcBPartial R p q).apply_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ns _ ↦ ?_
    rw [← Units.smul_def]; congr 1; exact Finset.prod_congr rfl fun a _ ↦ by simp
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]; exact Finset.sum_comm

/-- A minor vanishes if two distinct row indices coincide. -/
theorem minorPoly_eq_zero_of_row_eq {R : Type*} [CommRing R] {p q h : ℕ}
    {u : Fin h → Fin p} (v : Fin h → Fin q) {i j : Fin h} (hij : i ≠ j) (hu : u i = u j) :
    minorPoly (R := R) u v = 0 :=
  Matrix.det_zero_of_row_eq hij (by ext b; simp [hu])

/-- A minor vanishes if two distinct column indices coincide. -/
theorem minorPoly_eq_zero_of_col_eq {R : Type*} [CommRing R] {p q h : ℕ}
    (u : Fin h → Fin p) {v : Fin h → Fin q} {i j : Fin h} (hij : i ≠ j) (hv : v i = v j) :
    minorPoly (R := R) u v = 0 :=
  Matrix.det_zero_of_column_eq hij fun a ↦ by simp [hv]

/-- Any normalized derivative of a minor vanishes when a row or column index is repeated. -/
theorem arcBPartial_minorPoly_eq_zero_of_duplicate {R : Type*} [CommRing R] {p q h : ℕ}
    {u : Fin h → Fin p} {v : Fin h → Fin q} (k : ℕ)
    (hdup : ∃ i j : Fin h, i ≠ j ∧ (u i = u j ∨ v i = v j)) :
    arcBPartial R p q k (minorPoly (R := R) u v) = 0 := by
  rcases hdup with ⟨i, j, hij, hu | hv⟩
  · rw [minorPoly_eq_zero_of_row_eq v hij hu, map_zero]
  · rw [minorPoly_eq_zero_of_col_eq u hij hv, map_zero]

/-- Permuting rows by $\sigma$ and columns by $\sigma'$ multiplies `minorPoly u v` by
$\mathrm{sign}(\sigma)\,\mathrm{sign}(\sigma')$. -/
theorem minorPoly_comp_perm {R : Type*} [CommRing R] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) (σ σ' : Equiv.Perm (Fin h)) :
    minorPoly (R := R) (u ∘ σ) (v ∘ σ') =
      (Equiv.Perm.sign σ * Equiv.Perm.sign σ') • minorPoly (R := R) u v := by
  let M : Matrix (Fin h) (Fin h) (ArcMatPoly R p q) := Matrix.of fun a b ↦ arcX (u a) (v b) 0
  have hsub : (Matrix.of fun a b : Fin h ↦ arcX (R := R) (u (σ a)) (v (σ' b)) 0) =
      ((M.submatrix σ id)ᵀ.submatrix σ' id)ᵀ := by ext a b; rfl
  change (Matrix.of fun a b : Fin h ↦ arcX (R := R) (u (σ a)) (v (σ' b)) 0).det =
    (Equiv.Perm.sign σ * Equiv.Perm.sign σ') • M.det
  rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, Matrix.det_permute,
    Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]; ring

/-- Permuting rows by $\sigma$ and columns by $\sigma'$ multiplies $\bar\partial^k(u \mid v)$ by
$\mathrm{sign}(\sigma)\,\mathrm{sign}(\sigma')$. -/
theorem arcBPartial_minorPoly_comp_perm {R : Type*} [CommRing R] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) (k : ℕ) (σ σ' : Equiv.Perm (Fin h)) :
    arcBPartial R p q k (minorPoly (R := R) (u ∘ σ) (v ∘ σ')) =
      (Equiv.Perm.sign σ * Equiv.Perm.sign σ') • arcBPartial R p q k (minorPoly (R := R) u v) := by
  rw [minorPoly_comp_perm, Units.smul_def, map_zsmul, Units.smul_def]

end ArcDerivations

/-! ### 2. Minor sequences, determinantal arc ideals, and element sequences -/

/-- Strictly increasing rearrangement `Fin h ↪o Fin n` of `f : Fin h ↪ Fin n`. -/
def sortFinEmbedding {h n : ℕ} (f : Fin h ↪ Fin n) : Fin h ↪o Fin n :=
  (Finset.univ.image f).orderEmbOfFin (by simp [Finset.card_image_of_injective _ f.injective])

@[simp, grind =]
theorem image_univ_sortFinEmbedding {h n : ℕ} (f : Fin h ↪ Fin n) :
    Finset.univ.image (sortFinEmbedding f) = Finset.univ.image f := by
  ext x; simp [sortFinEmbedding]

/-- Sorting an already strictly increasing order embedding returns the original embedding. -/
@[simp, grind =]
theorem sortFinEmbedding_toEmbedding {h n : ℕ} (g : Fin h ↪o Fin n) :
    sortFinEmbedding g.toEmbedding = g := by
  apply DFunLike.coe_injective; symm
  exact Finset.orderEmbOfFin_unique (by simp [Finset.card_image_of_injective _ g.injective])
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) g.strictMono

/-- Two duplicate-free tuples with the same image set have identical `sortFinEmbedding`. -/
theorem sortFinEmbedding_eq_of_image_eq {h n : ℕ} {f₁ f₂ : Fin h ↪ Fin n}
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) :
    sortFinEmbedding f₁ = sortFinEmbedding f₂ := by
  apply DFunLike.coe_injective; symm
  refine Finset.orderEmbOfFin_unique
    (by simp [Finset.card_image_of_injective _ f₁.injective]) (fun i ↦ ?_)
    (sortFinEmbedding f₂).strictMono
  rw [himg, ← image_univ_sortFinEmbedding f₂]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

@[simp, grind =]
theorem sortFinEmbedding_comp_perm {h n : ℕ} (f : Fin h ↪ Fin n) (σ : Equiv.Perm (Fin h)) :
    sortFinEmbedding (σ.toEmbedding.trans f) = sortFinEmbedding f := by
  apply sortFinEmbedding_eq_of_image_eq; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Every entry of `sortFinEmbedding f` lies in the image of `f`. -/
@[simp]
theorem exists_preimage_sortFinEmbedding {h n : ℕ} (f : Fin h ↪ Fin n) (i : Fin h) :
    ∃ j : Fin h, f j = sortFinEmbedding f i := by
  have hmem : sortFinEmbedding f i ∈ Finset.univ.image f := by
    rw [← image_univ_sortFinEmbedding f]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩; exact ⟨j, hj⟩

/-- Canonical permutation $\sigma \in S_h$ sorting `f : Fin h ↪ Fin n` into strictly increasing
order: `f (sortPerm f i) = sortFinEmbedding f i`. -/
noncomputable def sortPerm {h n : ℕ} (f : Fin h ↪ Fin n) : Equiv.Perm (Fin h) :=
  Equiv.ofBijective
    (fun i ↦ Classical.choose (exists_preimage_sortFinEmbedding f i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      have hi := Classical.choose_spec (exists_preimage_sortFinEmbedding f i)
      have hj := Classical.choose_spec (exists_preimage_sortFinEmbedding f j)
      exact (sortFinEmbedding f).injective (hi.symm.trans ((congr_arg f hij).trans hj)), rfl⟩)

@[simp, grind =]
theorem apply_sortPerm {h n : ℕ} (f : Fin h ↪ Fin n) (i : Fin h) :
    f (sortPerm f i) = sortFinEmbedding f i :=
  Classical.choose_spec (exists_preimage_sortFinEmbedding f i)

/-- A minor generator sequence $J = \bar\partial^n(u_h, \dots, u_1 \mid v_1, \dots, v_h) \in
\mathcal{J}$ of positive size $h = \mathrm{sz}(J) \ge 1$ and weight $n = \mathrm{wt}(J) \ge 0$. -/
@[ext]
structure ArcMinorSeq (p q : ℕ) where
  /-- Minor size $h = \mathrm{sz}(J) \ge 1$. -/
  sz : ℕ
  /-- Positivity $1 \le \mathrm{sz}(J)$ of the minor size. -/
  sz_pos : 1 ≤ sz
  /-- Derivation weight $n = \mathrm{wt}(J)$ of the normalized minor derivative. -/
  wt : ℕ
  /-- Strictly increasing row indices $u_0 < \dots < u_{\mathrm{sz}-1}$ in $\mathrm{Fin}\,p$. -/
  u : Fin sz ↪o Fin p
  /-- Strictly increasing column indices $v_0 < \dots < v_{\mathrm{sz}-1}$ in $\mathrm{Fin}\,q$. -/
  v : Fin sz ↪o Fin q

namespace ArcMinorSeq

/-- Row-count bound $\mathrm{sz}(J) \le p$ for any $J \in \mathcal{J}$. -/
theorem sz_le_left {p q : ℕ} (J : ArcMinorSeq p q) : J.sz ≤ p := by
  simpa using Fintype.card_le_of_injective J.u J.u.injective

/-- Column-count bound $\mathrm{sz}(J) \le q$ for any $J \in \mathcal{J}$. -/
theorem sz_le_right {p q : ℕ} (J : ArcMinorSeq p q) : J.sz ≤ q := by
  simpa using Fintype.card_le_of_injective J.v J.v.injective

/-- Combined rank bound $\mathrm{sz}(J) \le \min(p, q)$ for any $J \in \mathcal{J}$. -/
theorem sz_le_min {p q : ℕ} (J : ArcMinorSeq p q) : J.sz ≤ min p q :=
  le_min J.sz_le_left J.sz_le_right

/-- Evaluation of $J \in \mathcal{J}$ as $\bar\partial^{\mathrm{wt}(J)} B_{u,v} \in
R[x^{(k)}_{ij}]$. -/
noncomputable def eval (R : Type*) [CommRing R] {p q : ℕ} (J : ArcMinorSeq p q) :
    ArcMatPoly R p q :=
  arcBPartial R p q J.wt (minorPoly (R := R) J.u J.v)

/-- Definitional unfolding of `ArcMinorSeq.eval`. -/
theorem eval_def (R : Type*) [CommRing R] {p q : ℕ} (J : ArcMinorSeq p q) :
    J.eval R = arcBPartial R p q J.wt (minorPoly (R := R) J.u J.v) := rfl

@[simp, grind =]
theorem map_eval {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ} (f : R →+* S)
    (J : ArcMinorSeq p q) : MvPolynomial.map f (J.eval R) = J.eval S := by
  rw [eval, eval, map_arcBPartial, map_minorPoly]

/-- Permuting rows and columns of $J \in \mathcal{J}$ by $\sigma, \sigma' \in S_{\mathrm{sz}(J)}$
multiplies $J.\mathrm{eval}\,R$ by $\mathrm{sign}(\sigma)\,\mathrm{sign}(\sigma')$. -/
@[simp, grind =]
theorem arcBPartial_minorPoly_comp_perm_eval (R : Type*) [CommRing R] {p q : ℕ}
    (J : ArcMinorSeq p q) (σ σ' : Equiv.Perm (Fin J.sz)) :
    arcBPartial R p q J.wt (minorPoly (R := R) (J.u ∘ σ) (J.v ∘ σ')) =
      (Equiv.Perm.sign σ * Equiv.Perm.sign σ') • J.eval R :=
  arcBPartial_minorPoly_comp_perm J.u J.v J.wt σ σ'

end ArcMinorSeq

/-- Size-1 minor generator sequence representing $x^{(k)}_{ij} \in \mathfrak{R}$. -/
def singleMinorSeq {p q : ℕ} (i : Fin p) (j : Fin q) (k : ℕ) : ArcMinorSeq p q where
  sz := 1
  sz_pos := le_rfl
  wt := k
  u := OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne
  v := OrderEmbedding.ofStrictMono (fun _ ↦ j) fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne

@[simp, grind =]
theorem eval_singleMinorSeq (R : Type*) [CommRing R] {p q : ℕ} (i : Fin p) (j : Fin q) (k : ℕ) :
    (singleMinorSeq i j k).eval R = arcX (R := R) i j k := by
  rw [ArcMinorSeq.eval, minorPoly]
  change arcBPartial R p q k (Matrix.of fun _ _ : Fin 1 ↦ arcX (R := R) i j 0).det = arcX i j k
  rw [Matrix.det_unique]; simp

/-- The determinantal arc ideal $\mathfrak{R}[h] \subseteq R[x^{(k)}_{ij}]$ generated by all
$\bar\partial^n B$ of $h$-minors $B$ ($\mathfrak{R}[0] = \top$). -/
noncomputable def arcMinorIdeal (R : Type*) [CommRing R] (p q h : ℕ) :
    Ideal (ArcMatPoly R p q) :=
  Ideal.span (Set.range fun x : (Fin h → Fin p) × (Fin h → Fin q) × ℕ ↦
    arcBPartial R p q x.2.2 (minorPoly (R := R) x.1 x.2.1))

/-- Definitional unfolding of `arcMinorIdeal`. -/
theorem arcMinorIdeal_def (R : Type*) [CommRing R] (p q h : ℕ) :
    arcMinorIdeal R p q h =
      Ideal.span (Set.range fun x : (Fin h → Fin p) × (Fin h → Fin q) × ℕ ↦
        arcBPartial R p q x.2.2 (minorPoly (R := R) x.1 x.2.1)) := rfl

@[simp, grind =]
theorem arcMinorIdeal_zero (R : Type*) [CommRing R] (p q : ℕ) : arcMinorIdeal R p q 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, arcMinorIdeal]
  refine Ideal.subset_span ⟨(Fin.elim0, Fin.elim0, 0), ?_⟩; simp [minorPoly]

/-- Every $J \in \mathcal{J}$ evaluates inside $\mathfrak{R}[\mathrm{sz}(J)]$. -/
theorem ArcMinorSeq.eval_mem_arcMinorIdeal (R : Type*) [CommRing R] {p q : ℕ}
    (J : ArcMinorSeq p q) : J.eval R ∈ arcMinorIdeal R p q J.sz :=
  Ideal.subset_span ⟨(J.u, J.v, J.wt), rfl⟩

/-- For $1 \le h$, $\mathfrak{R}[h]$ coincides with the ideal generated by all $J \in \mathcal{J}$
of size $\mathrm{sz}(J) = h$. -/
theorem arcMinorIdeal_eq_span_eval (R : Type*) [CommRing R] (p q : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    arcMinorIdeal R p q h =
      Ideal.span {f : ArcMatPoly R p q | ∃ J : ArcMinorSeq p q, J.sz = h ∧ J.eval R = f} := by
  apply le_antisymm
  · rw [arcMinorIdeal, Ideal.span_le]; rintro _ ⟨⟨u, v, n⟩, rfl⟩; dsimp only
    by_cases hu : Function.Injective u
    · by_cases hv : Function.Injective v
      · let uEmb : Fin h ↪ Fin p := ⟨u, hu⟩; let vEmb : Fin h ↪ Fin q := ⟨v, hv⟩
        let J : ArcMinorSeq p q := ⟨h, hh, n, sortFinEmbedding uEmb, sortFinEmbedding vEmb⟩
        have hu_eq : u = (J.u : Fin h → Fin p) ∘ (sortPerm uEmb).symm := by
          ext i; have h1 := apply_sortPerm uEmb ((sortPerm uEmb).symm i)
          rw [Equiv.apply_symm_apply] at h1
          exact congr_arg Fin.val (id h1 : uEmb i = J.u ((sortPerm uEmb).symm i))
        have hv_eq : v = (J.v : Fin h → Fin q) ∘ (sortPerm vEmb).symm := by
          ext i; have h1 := apply_sortPerm vEmb ((sortPerm vEmb).symm i)
          rw [Equiv.apply_symm_apply] at h1
          exact congr_arg Fin.val (id h1 : vEmb i = J.v ((sortPerm vEmb).symm i))
        change arcBPartial R p q n (minorPoly u v) ∈ _
        rw [hu_eq, hv_eq, arcBPartial_minorPoly_comp_perm, Units.smul_def, zsmul_eq_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨J, rfl, rfl⟩)
      · rw [Function.not_injective_iff] at hv; rcases hv with ⟨i, j, hvij, hij⟩
        rw [arcBPartial_minorPoly_eq_zero_of_duplicate n ⟨i, j, hij, Or.inr hvij⟩]
        exact Submodule.zero_mem _
    · rw [Function.not_injective_iff] at hu; rcases hu with ⟨i, j, huij, hij⟩
      rw [arcBPartial_minorPoly_eq_zero_of_duplicate n ⟨i, j, hij, Or.inl huij⟩]
      exact Submodule.zero_mem _
  · rw [Ideal.span_le]; rintro _ ⟨J, rfl, rfl⟩; exact J.eval_mem_arcMinorIdeal R

/-- Antitonicity of determinantal arc ideals: $h_1 \le h_2 \implies \mathfrak{R}[h_2] \subseteq
\mathfrak{R}[h_1]$. -/
theorem arcMinorIdeal_antitone (R : Type*) [CommRing R] (p q : ℕ) :
    Antitone (arcMinorIdeal R p q) := by
  refine antitone_nat_of_succ_le fun h ↦ ?_
  rw [arcMinorIdeal, Ideal.span_le]; rintro _ ⟨⟨u, v, n⟩, rfl⟩; dsimp only
  let M : Matrix (Fin (h + 1)) (Fin (h + 1)) (ArcMatPoly R p q) :=
    Matrix.of fun a b ↦ arcX (u a) (v b) 0
  have hlaplace : minorPoly (R := R) u v = ∑ j : Fin (h + 1),
      ((-1 : ArcMatPoly R p q) ^ (j : ℕ) * M 0 j) *
        minorPoly (R := R) (u ∘ Fin.succ) (v ∘ j.succAbove) := by
    rw [minorPoly_def]; exact Matrix.det_succ_row_zero M
  rw [hlaplace, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [arcBPartial_mul]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(u ∘ Fin.succ, v ∘ j.succAbove, n - i), rfl⟩)

/-- If $\min(p, q) < h$, then every $h$-minor vanishes identically, so $\mathfrak{R}[h] = \bot$. -/
theorem arcMinorIdeal_eq_bot_of_min_lt (R : Type*) [CommRing R] {p q h : ℕ}
    (hh : min p q < h) : arcMinorIdeal R p q h = ⊥ := by
  rw [arcMinorIdeal, Ideal.span_eq_bot]; rintro _ ⟨⟨u, v, n⟩, rfl⟩
  rcases min_lt_iff.mp hh with hp | hq
  · have hnu : ¬ Function.Injective u := fun hu ↦ by
      have hle : h ≤ p := by simpa using Fintype.card_le_of_injective u hu
      omega
    rw [Function.not_injective_iff] at hnu; rcases hnu with ⟨i, j, huij, hij⟩
    exact arcBPartial_minorPoly_eq_zero_of_duplicate n ⟨i, j, hij, Or.inl huij⟩
  · have hnv : ¬ Function.Injective v := fun hv ↦ by
      have hle : h ≤ q := by simpa using Fintype.card_le_of_injective v hv
      omega
    rw [Function.not_injective_iff] at hnv; rcases hnv with ⟨i, j, hvij, hij⟩
    exact arcBPartial_minorPoly_eq_zero_of_duplicate n ⟨i, j, hij, Or.inr hvij⟩

/-- Differential stability: $\mathfrak{R}[h]$ is closed under every normalized derivative
$\bar\partial^l$. -/
theorem arcBPartial_mem_arcMinorIdeal {R : Type*} [CommRing R] {p q h : ℕ}
    (l : ℕ) {f : ArcMatPoly R p q} (hf : f ∈ arcMinorIdeal R p q h) :
    arcBPartial R p q l f ∈ arcMinorIdeal R p q h := by
  induction hf using Submodule.span_induction generalizing l with
  | mem x hx =>
    rcases hx with ⟨⟨u, v, n⟩, rfl⟩; dsimp only; rw [(isIterative_arcBPartial R p q) l n]
    exact (arcMinorIdeal R p q h).nsmul_mem (Ideal.subset_span ⟨(u, v, l + n), rfl⟩) _
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ (ihx l) (ihy l)
  | smul c x _ ihx =>
    rw [smul_eq_mul, (arcBPartial R p q).apply_mul]
    exact Submodule.sum_mem _ fun ij _ ↦ Ideal.mul_mem_left _ _ (ihx ij.2)

/-- Determinantal arc quotient ring $\mathfrak{R}^R_h = R[x^{(k)}_{ij}] / \mathfrak{R}[h + 1]$. -/
abbrev ArcDetQuotient (R : Type*) [CommRing R] (p q h : ℕ) : Type _ :=
  ArcMatPoly R p q ⧸ arcMinorIdeal R p q (h + 1)

/-- Integral determinantal arc quotient ring $\mathfrak{R}_h = \mathfrak{R} /
\mathfrak{R}[h + 1]$. -/
abbrev IntArcDetQuotient (p q h : ℕ) : Type := ArcDetQuotient ℤ p q h

/-- Canonical quotient ring homomorphism $R[x^{(k)}_{ij}] \to \mathfrak{R}^R_h$. -/
noncomputable def arcDetQuotientMk (R : Type*) [CommRing R] (p q h : ℕ) :
    ArcMatPoly R p q →+* ArcDetQuotient R p q h :=
  Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1))

/-- An element sequence $E = ((u_h, k_h), \dots, (u_1, k_1) \mid (v_1, l_1), \dots, (v_h, l_h))
\in \mathcal{E}$ of positive size $h = \mathrm{sz}(E) \ge 1$. -/
@[ext]
structure ArcElemSeq (p q : ℕ) where
  /-- Sequence size $h = \mathrm{sz}(E) \ge 1$. -/
  sz : ℕ
  /-- Positivity $1 \le \mathrm{sz}(E)$ of the sequence size. -/
  sz_pos : 1 ≤ sz
  /-- Duplicate-free row indices $u_0, \dots, u_{\mathrm{sz}-1}$ in $\mathrm{Fin}\,p$. -/
  u : Fin sz ↪ Fin p
  /-- Left jet weights $k_0, \dots, k_{\mathrm{sz}-1}$. -/
  k : Fin sz → ℕ
  /-- Duplicate-free column indices $v_0, \dots, v_{\mathrm{sz}-1}$ in $\mathrm{Fin}\,q$. -/
  v : Fin sz ↪ Fin q
  /-- Right jet weights $l_0, \dots, l_{\mathrm{sz}-1}$. -/
  l : Fin sz → ℕ

namespace ArcElemSeq

/-- Total weight $\mathrm{wt}(E) = \sum_i k_i + \sum_i l_i$ of $E \in \mathcal{E}$. -/
def wt {p q : ℕ} (E : ArcElemSeq p q) : ℕ := (∑ i : Fin E.sz, E.k i) + ∑ i : Fin E.sz, E.l i

/-- Definitional unfolding of `ArcElemSeq.wt`. -/
theorem wt_def {p q : ℕ} (E : ArcElemSeq p q) :
    E.wt = (∑ i : Fin E.sz, E.k i) + ∑ i : Fin E.sz, E.l i := rfl

/-- Single-sum reformulation $\mathrm{wt}(E) = \sum_i (k_i + l_i)$. -/
theorem wt_eq_sum_add {p q : ℕ} (E : ArcElemSeq p q) :
    E.wt = ∑ i : Fin E.sz, (E.k i + E.l i) :=
  Finset.sum_add_distrib.symm

/-- The norm $\|E\| \in \mathcal{J}$ obtained by sorting the row and column indices of $E$. -/
def norm {p q : ℕ} (E : ArcElemSeq p q) : ArcMinorSeq p q where
  sz := E.sz
  sz_pos := E.sz_pos
  wt := E.wt
  u := sortFinEmbedding E.u
  v := sortFinEmbedding E.v

@[simp, grind =] theorem norm_sz {p q : ℕ} (E : ArcElemSeq p q) : E.norm.sz = E.sz := rfl
@[simp, grind =] theorem norm_wt {p q : ℕ} (E : ArcElemSeq p q) : E.norm.wt = E.wt := rfl
@[simp, grind =] theorem norm_u {p q : ℕ} (E : ArcElemSeq p q) :
    E.norm.u = sortFinEmbedding E.u := rfl
@[simp, grind =] theorem norm_v {p q : ℕ} (E : ArcElemSeq p q) :
    E.norm.v = sortFinEmbedding E.v := rfl

/-- Fiber membership predicate $E \in \mathcal{E}(J)$, i.e. $\|E\| = J$. -/
def MemFiber {p q : ℕ} (E : ArcElemSeq p q) (J : ArcMinorSeq p q) : Prop := E.norm = J

@[simp, grind =] theorem memFiber_iff {p q : ℕ} (E : ArcElemSeq p q) (J : ArcMinorSeq p q) :
    E.MemFiber J ↔ E.norm = J := Iff.rfl

/-- Prefix truncation $E(s) \in \mathcal{E}$ to the first $s$ entries ($1 \le s \le
\mathrm{sz}(E)$). -/
def trunc {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ E.sz) :
    ArcElemSeq p q where
  sz := s
  sz_pos := hs1
  u := (Fin.castLEOrderEmb hs).toEmbedding.trans E.u
  k := fun i ↦ E.k (Fin.castLE hs i)
  v := (Fin.castLEOrderEmb hs).toEmbedding.trans E.v
  l := fun i ↦ E.l (Fin.castLE hs i)

@[simp, grind =] theorem trunc_sz {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s ≤ E.sz) : (E.trunc s hs1 hs).sz = s := rfl
@[simp, grind =] theorem trunc_u_apply {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s ≤ E.sz) (i : Fin s) :
    @DFunLike.coe (Fin s ↪ Fin p) (Fin s) (fun _ ↦ Fin p) _ (E.trunc s hs1 hs).u i =
      E.u (Fin.castLE hs i) := rfl
@[simp, grind =] theorem trunc_k_apply {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s ≤ E.sz) (i : Fin s) : (E.trunc s hs1 hs).k i = E.k (Fin.castLE hs i) := rfl
@[simp, grind =] theorem trunc_v_apply {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s ≤ E.sz) (i : Fin s) :
    @DFunLike.coe (Fin s ↪ Fin q) (Fin s) (fun _ ↦ Fin q) _ (E.trunc s hs1 hs).v i =
      E.v (Fin.castLE hs i) := rfl
@[simp, grind =] theorem trunc_l_apply {p q : ℕ} (E : ArcElemSeq p q) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s ≤ E.sz) (i : Fin s) : (E.trunc s hs1 hs).l i = E.l (Fin.castLE hs i) := rfl

@[simp, grind =]
theorem trunc_self {p q : ℕ} (E : ArcElemSeq p q) : E.trunc E.sz E.sz_pos le_rfl = E := by
  rcases E with ⟨sz, sz_pos, u, k, v, l⟩
  apply ArcElemSeq.ext
  · rfl
  · exact heq_of_eq (Function.Embedding.ext fun _ ↦ rfl)
  · rfl
  · exact heq_of_eq (Function.Embedding.ext fun _ ↦ rfl)
  · rfl

end ArcElemSeq

end Papers.arxiv_2108_06864
