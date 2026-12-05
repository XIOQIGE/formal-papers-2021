module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongfang Zhang and Changjing Li, "Nonlinear mixed Jordan triple *-derivations on *-algebras",
arXiv:2112.04103, https://arxiv.org/abs/2112.04103. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Papers.arxiv_2112_04103.Defs

/-!
# Characterization of Nonlinear Mixed Jordan Triple $*$-Derivations

This module establishes the main equivalence characterizing nonlinear mixed Jordan triple
$*$-derivations on unital complex $*$-algebras containing a $*$-projection satisfying two-sided
faithfulness conditions, together with its specialization to prime unital complex $*$-algebras and
its concrete instantiation on $M_2(\mathbb{C})$.

Given a unital complex $*$-algebra $A$ and a $*$-projection $p \in A$ such that
$(\forall a \in A,\; x a p = 0) \implies x = 0$ and
$(\forall a \in A,\; x a (1 - p) = 0) \implies x = 0$, a (not necessarily linear or additive) map
$\Phi : A \to A$ satisfies
$$\Phi([a \bullet b, c]_*) =
  [\Phi(a) \bullet b, c]_* + [a \bullet \Phi(b), c]_* + [a \bullet b, \Phi(c)]_*$$
for all $a, b, c \in A$ if and only if $\Phi$ is an additive $*$-derivation. In any nontrivial ring,
the two faithfulness conditions automatically force $p \neq 0$ and $p \neq 1$; conversely, in any
prime unital complex $*$-algebra, every nontrivial $*$-projection ($p \neq 0$, $p \neq 1$) satisfies
both faithfulness conditions.

## Main declarations

* `StarAlgebra.ne_zero_of_forall_mul_mul_eq_zero`,
  `StarAlgebra.ne_one_of_forall_mul_mul_one_sub_eq_zero`: in a nontrivial unital ring, the
  right-sandwich faithfulness hypotheses force $p \neq 0$ and $p \neq 1$.
* `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_isAdditiveStarDerivation`: a map on a
  unital complex $*$-algebra with a faithful $*$-projection is a nonlinear mixed Jordan triple
  $*$-derivation if and only if it is an additive $*$-derivation.
* `StarAlgebra.isPrimeRing_of_forall_mul_mul_eq_zero`: constructor for `IsPrimeRing` on a nontrivial
  unital ring from the elementwise condition $(\forall r,\; a r b = 0) \implies a = 0 \vee b = 0$.
* `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing`: on a prime unital
  complex $*$-algebra with a nontrivial $*$-projection, nonlinear mixed Jordan triple
  $*$-derivations coincide with additive $*$-derivations.
* `StarAlgebra.isPrimeRing_matrix_fin_two_complex`,
  `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_matrix_fin_two_complex`: concrete
  primality witness and unconditional characterization on $M_2(\mathbb{C})$.

## Source correspondence

* `main.tex`, Section 2 (lines 108--433): main equivalence between
  nonlinear mixed Jordan triple $*$-derivations and additive $*$-derivations via two-sided Peirce
  decomposition, additivity across Peirce spaces, centrality and vanishing of $\Phi(1)$, skew Lie
  derivation reduction, and inner-derivation gauge normalization.
* `main.tex`, Section 3 (lines 438--445): elementwise primality
  criterion and specialization of the main equivalence to prime unital complex $*$-algebras
  containing a nontrivial $*$-projection.

## Formalization Notes

None.
-/

@[expose] public section

namespace StarAlgebra

/-! ### Nontriviality of faithful projections -/

section FaithfulProjectionNontrivial

/-- In a nontrivial unital ring, if $(\forall a,\; x a p = 0) \implies x = 0$ holds for all $x$,
then $p \neq 0$. -/
theorem ne_zero_of_forall_mul_mul_eq_zero {A : Type*} [Ring A] [Nontrivial A] {p : A}
    (hspade : ∀ x : A, (∀ a : A, x * a * p = 0) → x = 0) : p ≠ 0 := by
  intro hp0
  exact one_ne_zero (hspade 1 fun a ↦ by rw [hp0, mul_zero])

/-- In a nontrivial unital ring, if $(\forall a,\; x a (1 - p) = 0) \implies x = 0$ holds for all
$x$, then $p \neq 1$. -/
theorem ne_one_of_forall_mul_mul_one_sub_eq_zero {A : Type*} [Ring A] [Nontrivial A] {p : A}
    (hclub : ∀ x : A, (∀ a : A, x * a * (1 - p) = 0) → x = 0) : p ≠ 1 := by
  intro hp1
  exact one_ne_zero (hclub 1 fun a ↦ by rw [hp1, sub_self, mul_zero])

end FaithfulProjectionNontrivial

/-! ### Internal algebraic and Peirce-space lemmas for the main equivalence -/

private lemma two_I_ne_zero : (2 * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

private lemma four_I_ne_zero : (4 * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) Complex.I_ne_zero

section ScalarCancel

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma eq_of_smul_eq_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) {x y : A} (h : c • x = c • y) :
    x = y :=
  (inv_smul_smul₀ hc x).symm.trans (by rw [h, inv_smul_smul₀ hc y])

private lemma eq_zero_of_smul_eq_zero_of_ne_zero {c : ℂ} (hc : c ≠ 0) {x : A} (h : c • x = 0) :
    x = 0 :=
  eq_of_smul_eq_smul_of_ne_zero hc (by rwa [smul_zero])

private lemma eq_of_two_mul_eq {x y : A} (h : 2 * x = 2 * y) : x = y := by
  apply eq_of_smul_eq_smul_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)
  rwa [two_smul, ← two_mul, two_smul, ← two_mul]

private lemma eq_zero_of_two_mul_eq_zero {x : A} (h : 2 * x = 0) : x = 0 :=
  eq_of_two_mul_eq (by rwa [mul_zero])

end ScalarCancel

section PeirceBasic

variable {A : Type*} [Ring A] [Star A]

private lemma peirce_pair_mk {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (a : A) : e * (e * a * f) * f = e * a * f := by
  rw [← mul_assoc e (e * a) f, starProjection_mul_self_mul he, mul_starProjection_mul_self hf]

private lemma peirce_pair_mul_left {e f : A} (he : IsStarProjection e) {x : A}
    (hx : e * x * f = x) : e * x = x := by
  conv_lhs => rw [← hx]
  rw [← mul_assoc e (e * x) f, starProjection_mul_self_mul he, hx]

private lemma peirce_pair_mul_right {e f : A} (hf : IsStarProjection f) {x : A}
    (hx : e * x * f = x) : x * f = x := by
  conv_lhs => rw [← hx]
  rw [mul_starProjection_mul_self hf, hx]

private lemma peirce_diag_mk {q : A} (hq : IsStarProjection q) (a : A) :
    q * (q * a * q) * q = q * a * q :=
  peirce_pair_mk hq hq a

private lemma peirce_off_mk {q : A} (hq : IsStarProjection q) (a : A) :
    q * (q * a * (1 - q)) * (1 - q) = q * a * (1 - q) := by
  rw [← mul_assoc q (q * a) (1 - q), starProjection_mul_self_mul hq, mul_one_sub_mul_one_sub hq]

private lemma peirce_diag_mul_left {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * q = x) : q * x = x :=
  peirce_pair_mul_left hq hx

private lemma peirce_diag_mul_right {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * q = x) : x * q = x :=
  peirce_pair_mul_right hq hx

private lemma peirce_diag_one_sub_mul {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * q = x) : (1 - q) * x = 0 := by
  rw [← peirce_diag_mul_left hq hx, one_sub_mul_starProjection_mul hq]

private lemma peirce_diag_mul_one_sub {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * q = x) : x * (1 - q) = 0 := by
  rw [← peirce_diag_mul_right hq hx, mul_starProjection_mul_one_sub hq]

private lemma peirce_off_mul_left {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) : q * x = x :=
  peirce_pair_mul_left hq hx

private lemma peirce_off_mul_right {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) : x * (1 - q) = x := by
  conv_lhs => rw [← hx]
  rw [mul_one_sub_mul_one_sub hq, hx]

private lemma peirce_off_one_sub_mul {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) : (1 - q) * x = 0 := by
  rw [← peirce_off_mul_left hq hx, one_sub_mul_starProjection_mul hq]

private lemma peirce_off_mul_self_proj {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) : x * q = 0 := by
  rw [← peirce_off_mul_right hq hx, mul_one_sub_mul_starProjection hq]

end PeirceBasic

section StarRingHelpers

variable {A : Type*} [Ring A] [StarRing A]

private lemma peirce_pair_star {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    {x : A} (hx : e * x * f = x) : f * star x * e = star x := by
  rw [← star_starProjection_mul_starProjection he hf, hx]

private lemma peirce_diag_star {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * q = x) : q * star x * q = star x :=
  peirce_pair_star hq hq hx

private lemma peirce_off_star {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) : (1 - q) * star x * q = star x :=
  peirce_pair_star hq hq.one_sub hx

private lemma skewLieProd_jordanStarProd_one_one (x : A) :
    skewLieProd (jordanStarProd (1 : A) 1) x = 0 := by
  rw [jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left, skewLieProd_one_left, mul_zero]

/-! #### Triple-derivation cancellation templates -/

private lemma skewLieProd_sub_eq_zero_of_map_add_third {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) {a b c₁ c₂ : A}
    (hadd : Φ (skewLieProd (jordanStarProd a b) (c₁ + c₂)) =
      Φ (skewLieProd (jordanStarProd a b) c₁) + Φ (skewLieProd (jordanStarProd a b) c₂)) :
    skewLieProd (jordanStarProd a b) (Φ (c₁ + c₂) - Φ c₁ - Φ c₂) = 0 := by
  rw [hΦ.map_triple a b (c₁ + c₂), hΦ.map_triple a b c₁, hΦ.map_triple a b c₂] at hadd
  simp only [skewLieProd_add_right] at hadd
  rw [skewLieProd_sub_right, skewLieProd_sub_right]
  have h := sub_eq_zero.mpr hadd
  abel_nf at h ⊢
  exact h

private lemma skewLieProd_sub_eq_zero_of_map_add₃_third {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) {a b c₁ c₂ c₃ : A}
    (hadd : Φ (skewLieProd (jordanStarProd a b) (c₁ + c₂ + c₃)) =
      Φ (skewLieProd (jordanStarProd a b) c₁) +
        Φ (skewLieProd (jordanStarProd a b) c₂) +
        Φ (skewLieProd (jordanStarProd a b) c₃)) :
    skewLieProd (jordanStarProd a b) (Φ (c₁ + c₂ + c₃) - Φ c₁ - Φ c₂ - Φ c₃) = 0 := by
  rw [hΦ.map_triple a b (c₁ + c₂ + c₃), hΦ.map_triple a b c₁, hΦ.map_triple a b c₂,
    hΦ.map_triple a b c₃] at hadd
  simp only [skewLieProd_add_right] at hadd
  rw [skewLieProd_sub_right, skewLieProd_sub_right, skewLieProd_sub_right]
  have h := sub_eq_zero.mpr hadd
  abel_nf at h ⊢
  exact h

private lemma skewLieProd_sub_eq_zero_of_map_add₄_third {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) {a b c₁ c₂ c₃ c₄ : A}
    (hadd : Φ (skewLieProd (jordanStarProd a b) (c₁ + c₂ + c₃ + c₄)) =
      Φ (skewLieProd (jordanStarProd a b) c₁) +
        Φ (skewLieProd (jordanStarProd a b) c₂) +
        Φ (skewLieProd (jordanStarProd a b) c₃) +
        Φ (skewLieProd (jordanStarProd a b) c₄)) :
    skewLieProd (jordanStarProd a b)
      (Φ (c₁ + c₂ + c₃ + c₄) - Φ c₁ - Φ c₂ - Φ c₃ - Φ c₄) = 0 := by
  rw [hΦ.map_triple a b (c₁ + c₂ + c₃ + c₄), hΦ.map_triple a b c₁, hΦ.map_triple a b c₂,
    hΦ.map_triple a b c₃, hΦ.map_triple a b c₄] at hadd
  simp only [skewLieProd_add_right] at hadd
  rw [skewLieProd_sub_right, skewLieProd_sub_right, skewLieProd_sub_right, skewLieProd_sub_right]
  have h := sub_eq_zero.mpr hadd
  abel_nf at h ⊢
  exact h

private lemma skewLieProd_sub_eq_zero_of_map_add_second {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) {a b₁ b₂ c : A}
    (hadd : Φ (skewLieProd (jordanStarProd a (b₁ + b₂)) c) =
      Φ (skewLieProd (jordanStarProd a b₁) c) + Φ (skewLieProd (jordanStarProd a b₂) c)) :
    skewLieProd (jordanStarProd a (Φ (b₁ + b₂) - Φ b₁ - Φ b₂)) c = 0 := by
  rw [hΦ.map_triple a (b₁ + b₂) c, hΦ.map_triple a b₁ c, hΦ.map_triple a b₂ c] at hadd
  simp only [jordanStarProd_add_right, skewLieProd_add_left] at hadd
  rw [jordanStarProd_sub_right, jordanStarProd_sub_right, skewLieProd_sub_left,
    skewLieProd_sub_left]
  have h := sub_eq_zero.mpr hadd
  abel_nf at h ⊢
  exact h

private lemma probe_second_off_eq_zero {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) :
    skewLieProd (jordanStarProd 1 x) q = 0 := by
  have hsx : (1 - q) * star x * q = star x := peirce_off_star hq hx
  have hqs : q * star x = 0 := by
    rw [← peirce_pair_mul_left hq.one_sub hsx, starProjection_mul_one_sub_mul hq]
  rw [jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left, skewLieProd_def,
    peirce_off_mul_self_proj hq hx, hqs, sub_zero, mul_zero]

-- Claim 8: `Φ` preserves `star`.
private lemma map_star_of_map_skewLieProd {Φ : A → A}
    (hadd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) (h1 : Φ 1 = 0)
    (hskew : ∀ a b : A, Φ (skewLieProd a b) = skewLieProd (Φ a) b + skewLieProd a (Φ b))
    (a : A) : Φ (star a) = star (Φ a) := by
  have hsub : Φ (a - star a) = Φ a - Φ (star a) :=
    eq_sub_of_add_eq (by rw [← hadd, sub_add_cancel])
  have hs := hskew a 1
  rw [skewLieProd_one_right, hsub, h1, skewLieProd_zero_right, add_zero,
    skewLieProd_one_right] at hs
  exact sub_right_injective hs

/-! #### Claims 10--12 on complementary orthogonal $*$-projections `(e, f)` -/

-- Claim 10b: Diagonal Peirce invariance using faithfulness of `q`.
private lemma gauge_peirce_diag {φ : A → A} (hφ0 : φ 0 = 0)
    (hskew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b))
    {q : A} (hq : IsStarProjection q) (hφ1q : φ (1 - q) = 0)
    (hoff : ∀ {z : A}, q * z * (1 - q) = z → q * φ z * (1 - q) = φ z)
    (hfaith_q : ∀ x : A, (∀ b : A, x * b * q = 0) → x = 0)
    {a : A} (ha : q * a * q = a) :
    q * φ a * q = φ a := by
  have h1qa : skewLieProd (1 - q) a = 0 := by
    rw [skewLieProd_def, hq.one_sub.isSelfAdjoint.star_eq, peirce_diag_one_sub_mul hq ha,
      peirce_diag_mul_one_sub hq ha, sub_zero]
  have hcomm : (1 - q) * φ a = φ a * (1 - q) := by
    have h := hskew (1 - q) a
    rw [h1qa, hφ0, hφ1q, skewLieProd_zero_left, zero_add, skewLieProd_def,
      hq.one_sub.isSelfAdjoint.star_eq] at h
    exact sub_eq_zero.mp h.symm
  have h12 : q * φ a * (1 - q) = 0 := by
    rw [mul_assoc q (φ a) (1 - q), ← hcomm, starProjection_mul_one_sub_mul hq]
  have h21 : (1 - q) * φ a * q = 0 := by
    rw [hcomm, mul_one_sub_mul_starProjection hq]
  have hdec : φ a = q * φ a * q + (1 - q) * φ a * (1 - q) := by
    have hd := peirce_decomp q (φ a)
    rw [h12, h21, add_zero, add_zero] at hd
    exact hd
  have h22 : (1 - q) * φ a * (1 - q) = 0 := by
    refine hfaith_q ((1 - q) * φ a * (1 - q)) fun b ↦ ?_
    set c := q * star b * (1 - q)
    have hc : q * c * (1 - q) = c := peirce_off_mk hq (star b)
    have hkill : ∀ {x y : A}, q * x * (1 - q) = x → q * y * q = y → skewLieProd x y = 0 := by
      intro x y hx hy
      have hxy : x * y = 0 := by
        rw [← peirce_off_mul_right hq hx, mul_assoc x (1 - q) y, peirce_diag_one_sub_mul hq hy,
          mul_zero]
      have hyxs : y * star x = 0 := by
        rw [← peirce_diag_mul_right hq hy, mul_assoc y q (star x), ← peirce_off_star hq hx,
          ← mul_assoc q ((1 - q) * star x) q, starProjection_mul_one_sub_mul hq, zero_mul,
          mul_zero]
      rw [skewLieProd_def, hxy, hyxs, sub_zero]
    have h0 := hskew c a
    rw [hkill hc ha, hφ0, hkill (hoff hc) ha, zero_add, hdec, skewLieProd_add_right,
      hkill hc (peirce_diag_mk hq (φ a)), zero_add, skewLieProd_def] at h0
    have hl := congr((1 - q) * $h0).symm
    rw [mul_zero, mul_sub, ← mul_assoc (1 - q) c, peirce_off_one_sub_mul hq hc, zero_mul,
      zero_sub, neg_eq_zero, ← mul_assoc (1 - q) ((1 - q) * φ a * (1 - q)),
      peirce_diag_mul_left hq.one_sub (peirce_diag_mk hq.one_sub (φ a)),
      show star c = (1 - q) * b * q by
        simp only [c, star_starProjection_mul_starProjection hq hq.one_sub, star_star],
      ← mul_assoc ((1 - q) * φ a * (1 - q)) ((1 - q) * b) q,
      ← mul_assoc ((1 - q) * φ a * (1 - q)) (1 - q) b,
      mul_one_sub_mul_one_sub hq ((1 - q) * φ a)] at hl
    exact hl
  rw [h22, add_zero] at hdec
  exact hdec.symm

-- Claim 11(1): `φ (a * b) = φ a * b + a * φ b` for `a ∈ e A e`, `b ∈ e A f`.
private lemma gauge_mul_ee_ef {φ : A → A}
    (hskew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hfe0 : f * e = 0)
    (hee : ∀ {x : A}, e * x * e = x → e * φ x * e = φ x)
    (hef : ∀ {x : A}, e * x * f = x → e * φ x * f = φ x)
    {a b : A} (ha : e * a * e = a) (hb : e * b * f = b) :
    φ (a * b) = φ a * b + a * φ b := by
  have hskew_eq : ∀ {x y : A}, e * x * e = x → e * y * f = y → skewLieProd x y = x * y := by
    intro x y hx hy
    have hyx : y * star x = 0 := by
      conv_lhs => rw [← peirce_pair_mul_right hf hy]
      rw [← peirce_pair_mul_left he (peirce_pair_star he he hx),
        ← mul_assoc (y * f) e (star x), mul_assoc y f e, hfe0, mul_zero, zero_mul]
    rw [skewLieProd_def, hyx, sub_zero]
  rw [← hskew_eq ha hb, hskew, hskew_eq (hee ha) hb, hskew_eq ha (hef hb)]

-- Claim 11(2): `φ (a₁ * a₂) = φ a₁ * a₂ + a₁ * φ a₂` for `a₁, a₂ ∈ e A e`.
private lemma gauge_mul_ee_ee {φ : A → A}
    (hskew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hfe0 : f * e = 0)
    (hee : ∀ {x : A}, e * x * e = x → e * φ x * e = φ x)
    (hef : ∀ {x : A}, e * x * f = x → e * φ x * f = φ x)
    (hfaith_f : ∀ x : A, (∀ c : A, x * c * f = 0) → x = 0)
    {a₁ a₂ : A} (ha₁ : e * a₁ * e = a₁) (ha₂ : e * a₂ * e = a₂) :
    φ (a₁ * a₂) = φ a₁ * a₂ + a₁ * φ a₂ := by
  have ha12 : e * (a₁ * a₂) * e = a₁ * a₂ := by
    rw [← mul_assoc e a₁ a₂, peirce_pair_mul_left he ha₁, mul_assoc a₁ a₂ e,
      peirce_pair_mul_right he ha₂]
  set d := φ (a₁ * a₂) - φ a₁ * a₂ - a₁ * φ a₂
  have hd_e : d * e = d := by
    dsimp only [d]
    rw [sub_mul, sub_mul, peirce_pair_mul_right he (hee ha12), mul_assoc (φ a₁) a₂ e,
      peirce_pair_mul_right he ha₂, mul_assoc a₁ (φ a₂) e, peirce_pair_mul_right he (hee ha₂)]
  have hd0 : d = 0 := by
    refine hfaith_f d fun c ↦ ?_
    set c₁₂ := e * c * f
    have hc : e * c₁₂ * f = c₁₂ := peirce_pair_mk he hf c
    have ha₂c : e * (a₂ * c₁₂) * f = a₂ * c₁₂ := by
      rw [← mul_assoc e a₂ c₁₂, peirce_pair_mul_left he ha₂, mul_assoc a₂ c₁₂ f,
        peirce_pair_mul_right hf hc]
    have h1 := gauge_mul_ee_ef hskew he hf hfe0 hee hef ha12 hc
    have h2 : φ (a₁ * (a₂ * c₁₂)) = φ a₁ * (a₂ * c₁₂) + a₁ * (φ a₂ * c₁₂ + a₂ * φ c₁₂) := by
      rw [gauge_mul_ee_ef hskew he hf hfe0 hee hef ha₁ ha₂c,
        gauge_mul_ee_ef hskew he hf hfe0 hee hef ha₂ hc]
    rw [← mul_assoc a₁ a₂ c₁₂, h1, mul_add, ← mul_assoc (φ a₁) a₂ c₁₂, ← mul_assoc a₁ (φ a₂) c₁₂,
      ← mul_assoc a₁ a₂ (φ c₁₂)] at h2
    have hkey : d * c₁₂ =
        (φ (a₁ * a₂) * c₁₂ + a₁ * a₂ * φ c₁₂) -
          (φ a₁ * a₂ * c₁₂ + (a₁ * φ a₂ * c₁₂ + a₁ * a₂ * φ c₁₂)) := by
      dsimp only [d]; rw [sub_mul, sub_mul]; abel
    rw [h2, sub_self] at hkey
    simpa only [c₁₂, ← mul_assoc, hd_e] using hkey
  dsimp only [d] at hd0
  rw [sub_sub] at hd0
  exact sub_eq_zero.mp hd0

-- Claim 11(3): `φ (a * b) = φ a * b + a * φ b` for `a ∈ e A f`, `b ∈ f A e`.
private lemma gauge_mul_ef_fe {φ : A → A}
    (hskew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) (hef0 : e * f = 0)
    (hef : ∀ {x : A}, e * x * f = x → e * φ x * f = φ x)
    (hfe : ∀ {x : A}, f * x * e = x → f * φ x * e = φ x)
    {a b : A} (ha : e * a * f = a) (hb : f * b * e = b) :
    φ (a * b) = φ a * b + a * φ b := by
  have hskew_eq : ∀ {x y : A}, e * x * f = x → f * y * e = y → skewLieProd x y = x * y := by
    intro x y hx hy
    have hyx : y * star x = 0 := by
      rw [← peirce_pair_mul_right he hy, ← peirce_pair_star he hf hx,
        ← mul_assoc (y * e) (f * star x) e, mul_assoc y e (f * star x),
        ← mul_assoc e f (star x), hef0, zero_mul, mul_zero, zero_mul]
    rw [skewLieProd_def, hyx, sub_zero]
  rw [← hskew_eq ha hb, hskew, hskew_eq (hef ha) hb, hskew_eq ha (hfe hb)]

-- Claim 11(4): `φ (a * b) = φ a * b + a * φ b` for `a ∈ e A f`, `b ∈ f A f`.
private lemma gauge_mul_ef_ff {φ : A → A}
    (hskew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hef0 : e * f = 0) (hfe0 : f * e = 0)
    (hef : ∀ {x : A}, e * x * f = x → e * φ x * f = φ x)
    (hfe : ∀ {x : A}, f * x * e = x → f * φ x * e = φ x)
    (hff : ∀ {x : A}, f * x * f = x → f * φ x * f = φ x)
    (hfaith_e : ∀ x : A, (∀ c : A, x * c * e = 0) → x = 0)
    (hfaith_f : ∀ x : A, (∀ c : A, x * c * f = 0) → x = 0)
    {a b : A} (ha : e * a * f = a) (hb : f * b * f = b) :
    φ (a * b) = φ a * b + a * φ b := by
  have hab : e * (a * b) * f = a * b := by
    rw [← mul_assoc e a b, peirce_pair_mul_left he ha, mul_assoc a b f,
      peirce_pair_mul_right hf hb]
  set y := φ (a * b) - φ a * b - a * φ b
  have hey : e * y = y := by
    dsimp only [y]
    rw [mul_sub, mul_sub, peirce_pair_mul_left he (hef hab), ← mul_assoc e (φ a) b,
      peirce_pair_mul_left he (hef ha), ← mul_assoc e a (φ b), peirce_pair_mul_left he ha]
  have hsy_e : star y * e = star y := by
    rw [← he.isSelfAdjoint.star_eq, ← star_mul, hey]
  have hsy0 : star y = 0 := by
    refine hfaith_f (star y) fun c ↦ ?_
    set c₂₁ := f * star c * e
    have hc₂₁ : f * c₂₁ * e = c₂₁ := peirce_pair_mk hf he (star c)
    have hca : f * (c₂₁ * a) * f = c₂₁ * a := by
      rw [← mul_assoc f c₂₁ a, peirce_pair_mul_left hf hc₂₁, mul_assoc c₂₁ a f,
        peirce_pair_mul_right hf ha]
    have h1 := gauge_mul_ef_fe hskew hf he hfe0 hfe hef hc₂₁ hab
    have h2 : φ (c₂₁ * a * b) = (φ c₂₁ * a + c₂₁ * φ a) * b + c₂₁ * a * φ b := by
      rw [gauge_mul_ee_ee hskew hf he hef0 hff hfe hfaith_e hca hb,
        gauge_mul_ef_fe hskew hf he hfe0 hfe hef hc₂₁ ha]
    rw [mul_assoc c₂₁ a b, h1, add_mul, mul_assoc c₂₁ (φ a) b, mul_assoc c₂₁ a (φ b),
      mul_assoc (φ c₂₁) a b] at h2
    have hcy : c₂₁ * y = 0 := by
      have hkey : c₂₁ * y =
          (φ c₂₁ * (a * b) + c₂₁ * φ (a * b)) -
            (φ c₂₁ * (a * b) + c₂₁ * (φ a * b) + c₂₁ * (a * φ b)) := by
        dsimp only [y]; rw [mul_sub, mul_sub]; abel
      rw [h2, sub_self] at hkey
      exact hkey
    have hstar : star y * star c₂₁ = 0 := by rw [← star_mul c₂₁ y, hcy, star_zero]
    rw [show star c₂₁ = e * c * f by
          simp only [c₂₁, star_starProjection_mul_starProjection hf he, star_star],
      ← mul_assoc (star y) (e * c) f, ← mul_assoc (star y) e c, hsy_e] at hstar
    exact hstar
  have hy0 : y = 0 := by rw [← star_star y, hsy0, star_zero]
  dsimp only [y] at hy0
  rw [sub_sub] at hy0
  exact sub_eq_zero.mp hy0

-- Claim 12a: Left-projection Leibniz rule `φ ((e * a) * b) = φ (e * a) * b + (e * a) * φ b`.
private lemma gauge_mul_proj_left {φ : A → A}
    (hadd : ∀ u v : A, φ (u + v) = φ u + φ v)
    (hskew : ∀ u v : A, φ (skewLieProd u v) = skewLieProd (φ u) v + skewLieProd u (φ v))
    {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hsum : e + f = 1) (hef0 : e * f = 0) (hfe0 : f * e = 0)
    (hee : ∀ {x : A}, e * x * e = x → e * φ x * e = φ x)
    (hef : ∀ {x : A}, e * x * f = x → e * φ x * f = φ x)
    (hfe : ∀ {x : A}, f * x * e = x → f * φ x * e = φ x)
    (hff : ∀ {x : A}, f * x * f = x → f * φ x * f = φ x)
    (hfaith_e : ∀ x : A, (∀ c : A, x * c * e = 0) → x = 0)
    (hfaith_f : ∀ x : A, (∀ c : A, x * c * f = 0) → x = 0)
    (a b : A) :
    φ ((e * a) * b) = φ (e * a) * b + (e * a) * φ b := by
  have hsplit : ∀ {r s : A}, r + s = 1 → ∀ z : A, r * z = r * z * r + r * z * s :=
    fun hrs z ↦ by rw [← mul_add, hrs, mul_one]
  have hfe_sum : f + e = 1 := by rwa [add_comm]
  have hdec4 : ∀ z : A, z = (e * z * e + e * z * f) + (f * z * e + f * z * f) := fun z ↦ by
    have hez := hsplit hsum z
    have hfz := hsplit hfe_sum z
    rw [add_comm (f * z * f) (f * z * e)] at hfz
    rw [← hez, ← hfz, ← add_mul, hsum, one_mul]
  have he_φb : e * φ b = φ (e * b * e) + φ (e * b * f) := by
    conv_lhs => rw [hdec4 b]
    rw [hadd, hadd, hadd, mul_add, mul_add, mul_add,
      peirce_pair_mul_left he (hee (peirce_pair_mk he he b)),
      peirce_pair_mul_left he (hef (peirce_pair_mk he hf b)),
      ← peirce_pair_mul_left hf (hfe (peirce_pair_mk hf he b)),
      ← mul_assoc e f, hef0, zero_mul,
      ← peirce_pair_mul_left hf (hff (peirce_pair_mk hf hf b)),
      ← mul_assoc e f, hef0, zero_mul, add_zero, add_zero]
  have hf_φb : f * φ b = φ (f * b * e) + φ (f * b * f) := by
    conv_lhs => rw [hdec4 b]
    rw [hadd, hadd, hadd, mul_add, mul_add, mul_add,
      ← peirce_pair_mul_left he (hee (peirce_pair_mk he he b)),
      ← mul_assoc f e, hfe0, zero_mul,
      ← peirce_pair_mul_left he (hef (peirce_pair_mk he hf b)),
      ← mul_assoc f e, hfe0, zero_mul, add_zero, zero_add,
      peirce_pair_mul_left hf (hfe (peirce_pair_mk hf he b)),
      peirce_pair_mul_left hf (hff (peirce_pair_mk hf hf b))]
  have h11 : φ ((e * a * e) * b) = φ (e * a * e) * b + (e * a * e) * φ b := by
    have ha11 := peirce_pair_mk he he a
    have hprod_e : ∀ {u : A}, e * u * e = u → u * b = u * (e * b * e) + u * (e * b * f) :=
      fun {u} hu ↦ by
        conv_lhs => rw [← peirce_pair_mul_right he hu, mul_assoc u e b, hsplit hsum b, mul_add]
    have hu_φb : (e * a * e) * φ b = (e * a * e) * φ (e * b * e) + (e * a * e) * φ (e * b * f) := by
      conv_lhs => rw [← peirce_pair_mul_right he ha11]
      rw [mul_assoc (e * a * e) e (φ b), he_φb, mul_add]
    rw [hprod_e ha11, hadd,
      gauge_mul_ee_ee hskew he hf hfe0 hee hef hfaith_f ha11 (peirce_pair_mk he he b),
      gauge_mul_ee_ef hskew he hf hfe0 hee hef ha11 (peirce_pair_mk he hf b),
      hprod_e (hee ha11), hu_φb]
    abel
  have h12 : φ ((e * a * f) * b) = φ (e * a * f) * b + (e * a * f) * φ b := by
    have ha12 := peirce_pair_mk he hf a
    have hprod_f : ∀ {u : A}, e * u * f = u → u * b = u * (f * b * e) + u * (f * b * f) :=
      fun {u} hu ↦ by
        conv_lhs =>
          rw [← peirce_pair_mul_right hf hu, mul_assoc u f b, hsplit hfe_sum b,
            add_comm (f * b * f) (f * b * e), mul_add]
    have hu_φb : (e * a * f) * φ b = (e * a * f) * φ (f * b * e) + (e * a * f) * φ (f * b * f) := by
      conv_lhs => rw [← peirce_pair_mul_right hf ha12]
      rw [mul_assoc (e * a * f) f (φ b), hf_φb, mul_add]
    rw [hprod_f ha12, hadd,
      gauge_mul_ef_fe hskew he hf hef0 hef hfe ha12 (peirce_pair_mk hf he b),
      gauge_mul_ef_ff hskew he hf hef0 hfe0 hef hfe hff hfaith_e hfaith_f ha12
        (peirce_pair_mk hf hf b),
      hprod_f (hef ha12), hu_φb]
    abel
  rw [hsplit hsum a, add_mul, hadd, h11, h12, hadd, add_mul, add_mul]
  abel

-- Claim 12: Full Leibniz derivation property for `φ`.
private lemma gauge_isAdditiveDerivation {φ : A → A}
    (hadd : ∀ u v : A, φ (u + v) = φ u + φ v)
    (hskew : ∀ u v : A, φ (skewLieProd u v) = skewLieProd (φ u) v + skewLieProd u (φ v))
    {p : A} (hp : IsStarProjection p)
    (hdiag_p : ∀ {z : A}, p * z * p = z → p * φ z * p = φ z)
    (hoff_p : ∀ {z : A}, p * z * (1 - p) = z → p * φ z * (1 - p) = φ z)
    (hopOff_p : ∀ {z : A}, (1 - p) * z * p = z → (1 - p) * φ z * p = φ z)
    (hcompDiag_p : ∀ {z : A}, (1 - p) * z * (1 - p) = z → (1 - p) * φ z * (1 - p) = φ z)
    (hspade : ∀ x : A, (∀ a : A, x * a * p = 0) → x = 0)
    (hclub : ∀ x : A, (∀ a : A, x * a * (1 - p) = 0) → x = 0) :
    IsAdditiveDerivation φ := by
  refine ⟨hadd, fun a b ↦ ?_⟩
  have hsum : p + (1 - p) = 1 := add_sub_cancel p 1
  have h1 := gauge_mul_proj_left hadd hskew hp hp.one_sub hsum hp.mul_one_sub_self
    hp.one_sub_mul_self hdiag_p hoff_p hopOff_p hcompDiag_p hspade hclub a b
  have h2 := gauge_mul_proj_left hadd hskew hp.one_sub hp (add_comm p (1 - p) ▸ hsum)
    hp.one_sub_mul_self hp.mul_one_sub_self hcompDiag_p hopOff_p hoff_p hdiag_p hclub hspade a b
  have ha : p * a + (1 - p) * a = a := by rw [← add_mul, hsum, one_mul]
  conv_lhs => rw [← ha]
  rw [add_mul, hadd, h1, h2]
  conv_rhs => rw [← ha]
  rw [hadd, add_mul, add_mul]
  abel

end StarRingHelpers

section ComplexAlgebraHelpers

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

private lemma probe_second_corner_eq_zero {q : A} (hq : IsStarProjection q) {t : A}
    (ht : skewLieProd (jordanStarProd 1 t) q = 0) :
    (1 - q) * t * q = 0 := by
  rw [jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left] at ht
  have h0 : t * q - q * star t = 0 := by
    rw [← skewLieProd_def]; exact eq_zero_of_two_mul_eq_zero ht
  have h1q : (1 - q) * (t * q - q * star t) * q = 0 := by rw [h0, mul_zero, zero_mul]
  rw [mul_sub (1 - q) (t * q) (q * star t), sub_mul, ← mul_assoc (1 - q) t q,
    mul_starProjection_mul_self hq, one_sub_mul_starProjection_mul hq, zero_mul, sub_zero] at h1q
  exact h1q

-- Claim 3a: `Φ 1` is self-adjoint.
private lemma isSelfAdjoint_map_one {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) : IsSelfAdjoint (Φ 1) := by
  have h1 := hΦ.map_triple 1 1 1
  have ht1 : skewLieProd (jordanStarProd (Φ 1) 1) 1 = 0 := by
    rw [jordanStarProd_one_right, skewLieProd_one_right, star_add, star_star]; abel
  rw [skewLieProd_jordanStarProd_one_one, hΦ.map_zero, ht1, skewLieProd_jordanStarProd_one_one,
    zero_add, add_zero, jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left,
    skewLieProd_one_right] at h1
  exact isSelfAdjoint_iff.mpr (sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero h1.symm)).symm

-- Claim 3b: `Φ 1` is central in `A`.
private lemma commute_map_one {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    (a : A) : Φ 1 * a = a * Φ 1 := by
  have hsa := isSelfAdjoint_map_one hΦ
  have h1 := hΦ.map_triple 1 1 a
  have ht1 : jordanStarProd (Φ 1) 1 = 2 * Φ 1 := by
    rw [jordanStarProd_one_right, hsa.star_eq, ← two_mul]
  rw [skewLieProd_jordanStarProd_one_one, hΦ.map_zero, ht1,
    jordanStarProd_one_left_eq_two_mul (Φ 1), skewLieProd_jordanStarProd_one_one, add_zero,
    skewLieProd_two_mul_left, ← two_mul] at h1
  have hskew : skewLieProd (Φ 1) a = 0 :=
    eq_zero_of_two_mul_eq_zero (eq_zero_of_two_mul_eq_zero h1.symm)
  rw [skewLieProd_def, hsa.star_eq] at hskew
  exact sub_eq_zero.mp hskew

-- Claim 7: `Φ` is a skew Lie derivation.
private lemma map_skewLieProd_of_map_one_eq_zero {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    (hadd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) (h1 : Φ 1 = 0) (a b : A) :
    Φ (skewLieProd a b) = skewLieProd (Φ a) b + skewLieProd a (Φ b) := by
  have ht := hΦ.map_triple 1 a b
  rw [jordanStarProd_one_left_eq_two_mul a, skewLieProd_two_mul_left a b, two_mul, hadd,
    ← two_mul, h1, jordanStarProd_zero_left, skewLieProd_zero_left, zero_add,
    jordanStarProd_one_left_eq_two_mul (Φ a), skewLieProd_two_mul_left (Φ a) b,
    skewLieProd_two_mul_left a (Φ b), ← mul_add] at ht
  exact eq_of_two_mul_eq ht

-- Claim 10a: Off-diagonal Peirce invariance for any skew Lie derivation killing `q`.
private lemma gauge_peirce_off {φ : A → A}
    (hskew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b))
    {q : A} (hq : IsStarProjection q) (hφq : φ q = 0) {a : A} (ha : q * a * (1 - q) = a) :
    q * φ a * (1 - q) = φ a := by
  have hqa : skewLieProd q a = a := by
    rw [skewLieProd_def, hq.isSelfAdjoint.star_eq, peirce_off_mul_left hq ha,
      peirce_off_mul_self_proj hq ha, sub_zero]
  have hφa : φ a = q * φ a - φ a * q := by
    have h := hskew q a
    rw [hqa, hφq, skewLieProd_zero_left, zero_add, skewLieProd_def, hq.isSelfAdjoint.star_eq] at h
    exact h
  have h11 : q * φ a * q = 0 := by
    conv_lhs => rw [hφa]
    rw [mul_sub q (q * φ a) (φ a * q), sub_mul, starProjection_mul_self_mul hq,
      ← mul_assoc q (φ a) q, mul_starProjection_mul_self hq, sub_self]
  have h22 : (1 - q) * φ a * (1 - q) = 0 := by
    conv_lhs => rw [hφa]
    rw [mul_sub (1 - q) (q * φ a) (φ a * q), sub_mul, one_sub_mul_starProjection_mul hq,
      zero_mul, ← mul_assoc (1 - q) (φ a) q, mul_starProjection_mul_one_sub hq, sub_zero]
  have h21 : (1 - q) * φ a * q = 0 := by
    have h2 : (1 - q) * φ a * q = -((1 - q) * φ a * q) := by
      conv_lhs => rw [hφa]
      rw [mul_sub (1 - q) (q * φ a) (φ a * q), sub_mul, one_sub_mul_starProjection_mul hq,
        zero_mul, ← mul_assoc (1 - q) (φ a) q, mul_starProjection_mul_self hq, zero_sub]
    exact eq_zero_of_two_mul_eq_zero (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h2)
  have hdec := peirce_decomp q (φ a)
  rw [h11, h21, h22, zero_add, add_zero, add_zero] at hdec
  exact hdec.symm

end ComplexAlgebraHelpers

section ComplexStarAlgebraHelpers

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-! #### Probe bracket evaluations and Peirce corner vanishing -/

private lemma probe_selfAdjoint_I_smul {s : A} (hs : IsSelfAdjoint s) (x : A) :
    skewLieProd (jordanStarProd 1 (Complex.I • s)) x = (2 * Complex.I) • (s * x + x * s) := by
  have h2 : IsSelfAdjoint (2 : ℂ) :=
    isSelfAdjoint_iff.mpr (by rw [Complex.star_def, map_ofNat])
  rw [jordanStarProd_smul_right, jordanStarProd_one_left, ← two_smul ℂ s, smul_smul,
    mul_comm Complex.I 2, mul_smul (2 : ℂ) Complex.I s,
    skewLieProd_smul_left_of_isSelfAdjoint h2, skewLieProd_I_smul_left, smul_smul,
    jordanStarProd_def, hs.star_eq]

private lemma probe_diff_eq {q : A} (hq : IsStarProjection q) (x : A) :
    skewLieProd (jordanStarProd 1 (Complex.I • ((1 - q) - q))) x =
      (2 * Complex.I) • (((1 - q) - q) * x + x * ((1 - q) - q)) :=
  probe_selfAdjoint_I_smul (hq.one_sub.isSelfAdjoint.sub hq.isSelfAdjoint) x

private lemma probe_diff_off_eq_zero {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) :
    skewLieProd (jordanStarProd 1 (Complex.I • ((1 - q) - q))) x = 0 := by
  rw [probe_diff_eq hq, sub_mul, mul_sub, peirce_off_one_sub_mul hq hx,
    peirce_off_mul_left hq hx, peirce_off_mul_right hq hx, peirce_off_mul_self_proj hq hx]
  simp

private lemma probe_diff_opOff_eq_zero {q : A} (hq : IsStarProjection q) {x : A}
    (hx : (1 - q) * x * q = x) :
    skewLieProd (jordanStarProd 1 (Complex.I • ((1 - q) - q))) x = 0 := by
  have hx' : (1 - q) * x * (1 - (1 - q)) = x := by rwa [sub_sub_cancel]
  have h0 := probe_diff_off_eq_zero hq.one_sub hx'
  have hneg : (1 - (1 - q)) - (1 - q) = -((1 - q) - q) := by abel
  rwa [hneg, smul_neg, jordanStarProd_neg_right, skewLieProd_neg_left, neg_eq_zero] at h0

private lemma probe_diff_corners_eq_zero {q : A} (hq : IsStarProjection q) {t : A}
    (ht : skewLieProd (jordanStarProd 1 (Complex.I • ((1 - q) - q))) t = 0) :
    q * t * q = 0 ∧ (1 - q) * t * (1 - q) = 0 := by
  rw [probe_diff_eq hq] at ht
  have h0 : ((1 - q) - q) * t + t * ((1 - q) - q) = 0 :=
    eq_zero_of_smul_eq_zero_of_ne_zero two_I_ne_zero ht
  have hq_l : q * ((1 - q) - q) = -q := by
    rw [mul_sub q (1 - q) q, hq.mul_one_sub_self, hq.isIdempotentElem, zero_sub]
  have hq_r : ((1 - q) - q) * q = -q := by
    rw [sub_mul (1 - q) q q, hq.one_sub_mul_self, hq.isIdempotentElem, zero_sub]
  have hr_l : (1 - q) * ((1 - q) - q) = 1 - q := by
    rw [mul_sub (1 - q) (1 - q) q, hq.isIdempotentElem.one_sub, hq.one_sub_mul_self, sub_zero]
  have hr_r : ((1 - q) - q) * (1 - q) = 1 - q := by
    rw [sub_mul (1 - q) q (1 - q), hq.isIdempotentElem.one_sub, hq.mul_one_sub_self, sub_zero]
  refine ⟨?_, ?_⟩
  · have hq0 : q * (((1 - q) - q) * t + t * ((1 - q) - q)) * q = 0 := by
      rw [h0, mul_zero, zero_mul]
    rw [mul_add q, add_mul, ← mul_assoc q (1 - q - q) t, hq_l, neg_mul, neg_mul,
      ← mul_assoc q t (1 - q - q), mul_assoc (q * t) (1 - q - q) q, hq_r, mul_neg,
      ← neg_add, ← two_mul, neg_eq_zero] at hq0
    exact eq_zero_of_two_mul_eq_zero hq0
  · have hr0 : (1 - q) * (((1 - q) - q) * t + t * ((1 - q) - q)) * (1 - q) = 0 := by
      rw [h0, mul_zero, zero_mul]
    rw [mul_add (1 - q), add_mul, ← mul_assoc (1 - q) (1 - q - q) t, hr_l,
      ← mul_assoc (1 - q) t (1 - q - q), mul_assoc ((1 - q) * t) (1 - q - q) (1 - q), hr_r,
      ← two_mul] at hr0
    exact eq_zero_of_two_mul_eq_zero hr0

private lemma probe_proj_eq {q : A} (hq : IsStarProjection q) (x : A) :
    skewLieProd (jordanStarProd 1 (Complex.I • q)) x = (2 * Complex.I) • (q * x + x * q) :=
  probe_selfAdjoint_I_smul hq.isSelfAdjoint x

private lemma probe_proj_comp_diag_eq_zero {q : A} (hq : IsStarProjection q) {x : A}
    (hx : (1 - q) * x * (1 - q) = x) :
    skewLieProd (jordanStarProd 1 (Complex.I • q)) x = 0 := by
  have hqx : q * x = 0 := by
    simpa only [sub_sub_cancel] using peirce_diag_one_sub_mul hq.one_sub hx
  have hxq : x * q = 0 := by
    simpa only [sub_sub_cancel] using peirce_diag_mul_one_sub hq.one_sub hx
  rw [probe_proj_eq hq, hqx, hxq, add_zero, smul_zero]

private lemma probe_proj_one_sub_off {q : A} (hq : IsStarProjection q) {x : A}
    (hx : q * x * (1 - q) = x) :
    q * skewLieProd (jordanStarProd 1 (Complex.I • (1 - q))) x * (1 - q) =
      skewLieProd (jordanStarProd 1 (Complex.I • (1 - q))) x := by
  rw [probe_proj_eq hq.one_sub, peirce_off_one_sub_mul hq hx, peirce_off_mul_right hq hx,
    zero_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

private lemma probe_proj_one_sub_opOff {q : A} (hq : IsStarProjection q) {x : A}
    (hx : (1 - q) * x * q = x) :
    (1 - q) * skewLieProd (jordanStarProd 1 (Complex.I • (1 - q))) x * q =
      skewLieProd (jordanStarProd 1 (Complex.I • (1 - q))) x := by
  have hx' : (1 - q) * x * (1 - (1 - q)) = x := by rwa [sub_sub_cancel]
  rw [probe_proj_eq hq.one_sub, peirce_off_mul_left hq.one_sub hx',
    peirce_off_mul_self_proj hq.one_sub hx', add_zero, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, hx]

private lemma probe_proj_corners_eq_zero {q : A} (hq : IsStarProjection q) {t : A}
    (ht : skewLieProd (jordanStarProd 1 (Complex.I • q)) t = 0) :
    q * t * q = 0 ∧ q * t * (1 - q) = 0 ∧ (1 - q) * t * q = 0 := by
  rw [probe_proj_eq hq] at ht
  have h0 : q * t + t * q = 0 := eq_zero_of_smul_eq_zero_of_ne_zero two_I_ne_zero ht
  refine ⟨?_, ?_, ?_⟩
  · have hqq : q * (q * t + t * q) * q = 0 := by rw [h0, mul_zero, zero_mul]
    rw [mul_add q, add_mul, starProjection_mul_self_mul hq, ← mul_assoc q t q,
      mul_starProjection_mul_self hq, ← two_mul] at hqq
    exact eq_zero_of_two_mul_eq_zero hqq
  · have hq1 : q * (q * t + t * q) * (1 - q) = 0 := by rw [h0, mul_zero, zero_mul]
    rw [mul_add q, add_mul, starProjection_mul_self_mul hq, ← mul_assoc q t q,
      mul_starProjection_mul_one_sub hq, add_zero] at hq1
    exact hq1
  · have h1q : (1 - q) * (q * t + t * q) * q = 0 := by rw [h0, mul_zero, zero_mul]
    rw [mul_add (1 - q), add_mul, one_sub_mul_starProjection_mul hq, zero_mul, zero_add,
      ← mul_assoc (1 - q) t q, mul_starProjection_mul_self hq] at h1q
    exact h1q

/-! #### Claim 2 (Steps 2.1--2.5): Additivity of $\Phi$ -/

-- Step 2.1: Additivity between opposite off-diagonal Peirce spaces.
private lemma map_add_off_off {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    {q : A} (hq : IsStarProjection q) {a₁₂ b₂₁ : A}
    (ha : q * a₁₂ * (1 - q) = a₁₂) (hb : (1 - q) * b₂₁ * q = b₂₁) :
    Φ (a₁₂ + b₂₁) = Φ a₁₂ + Φ b₂₁ := by
  set t := Φ (a₁₂ + b₂₁) - Φ a₁₂ - Φ b₂₁
  have ht_diff : skewLieProd (jordanStarProd 1 (Complex.I • ((1 - q) - q))) t = 0 := by
    apply skewLieProd_sub_eq_zero_of_map_add_third hΦ
    rw [skewLieProd_add_right, probe_diff_off_eq_zero hq ha, probe_diff_opOff_eq_zero hq hb,
      add_zero, hΦ.map_zero, add_zero]
  obtain ⟨ht11, ht22⟩ := probe_diff_corners_eq_zero hq ht_diff
  have ht21 : (1 - q) * t * q = 0 := by
    apply probe_second_corner_eq_zero hq
    apply skewLieProd_sub_eq_zero_of_map_add_second hΦ
    rw [jordanStarProd_add_right, skewLieProd_add_left, probe_second_off_eq_zero hq ha, zero_add,
      hΦ.map_zero, zero_add]
  have ht12 : q * t * (1 - q) = 0 := by
    have ht_alt : Φ (b₂₁ + a₁₂) - Φ b₂₁ - Φ a₁₂ = t := by
      dsimp only [t]; rw [add_comm b₂₁ a₁₂]; abel
    have hb' : (1 - q) * b₂₁ * (1 - (1 - q)) = b₂₁ := by rwa [sub_sub_cancel]
    have h0 : (1 - (1 - q)) * (Φ (b₂₁ + a₁₂) - Φ b₂₁ - Φ a₁₂) * (1 - q) = 0 := by
      apply probe_second_corner_eq_zero hq.one_sub
      apply skewLieProd_sub_eq_zero_of_map_add_second hΦ
      rw [jordanStarProd_add_right, skewLieProd_add_left,
        probe_second_off_eq_zero hq.one_sub hb', zero_add, hΦ.map_zero, zero_add]
    rwa [sub_sub_cancel, ht_alt] at h0
  have ht0 : t = 0 := eq_zero_of_peirce_eq_zero ht11 ht12 ht21 ht22
  dsimp only [t] at ht0
  rw [sub_sub] at ht0
  exact sub_eq_zero.mp ht0

-- Step 2.2: Additivity on one diagonal corner plus both off-diagonal corners.
private lemma map_add_diag_off_off {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    {q : A} (hq : IsStarProjection q) {a₁₁ b₁₂ c₂₁ : A}
    (ha : q * a₁₁ * q = a₁₁) (hb : q * b₁₂ * (1 - q) = b₁₂) (hc : (1 - q) * c₂₁ * q = c₂₁) :
    Φ (a₁₁ + b₁₂ + c₂₁) = Φ a₁₁ + Φ b₁₂ + Φ c₂₁ := by
  set t := Φ (a₁₁ + b₁₂ + c₂₁) - Φ a₁₁ - Φ b₁₂ - Φ c₂₁
  have ha' : (1 - (1 - q)) * a₁₁ * (1 - (1 - q)) = a₁₁ := by rwa [sub_sub_cancel]
  have ht_proj : skewLieProd (jordanStarProd 1 (Complex.I • (1 - q))) t = 0 := by
    apply skewLieProd_sub_eq_zero_of_map_add₃_third hΦ
    rw [skewLieProd_add_right, skewLieProd_add_right, probe_proj_comp_diag_eq_zero hq.one_sub ha',
      zero_add, hΦ.map_zero, zero_add]
    exact map_add_off_off hΦ hq (probe_proj_one_sub_off hq hb) (probe_proj_one_sub_opOff hq hc)
  obtain ⟨ht22, ht21', ht12'⟩ := probe_proj_corners_eq_zero hq.one_sub ht_proj
  have ht21 : (1 - q) * t * q = 0 := by simpa only [sub_sub_cancel] using ht21'
  have ht12 : q * t * (1 - q) = 0 := by simpa only [sub_sub_cancel] using ht12'
  have ht_diff : skewLieProd (jordanStarProd 1 (Complex.I • ((1 - q) - q))) t = 0 := by
    apply skewLieProd_sub_eq_zero_of_map_add₃_third hΦ
    rw [skewLieProd_add_right, skewLieProd_add_right, probe_diff_off_eq_zero hq hb,
      probe_diff_opOff_eq_zero hq hc, add_zero, add_zero, hΦ.map_zero, add_zero, add_zero]
  have ht11 : q * t * q = 0 := (probe_diff_corners_eq_zero hq ht_diff).1
  have ht0 : t = 0 := eq_zero_of_peirce_eq_zero ht11 ht12 ht21 ht22
  dsimp only [t] at ht0
  rw [sub_sub, sub_sub, ← add_assoc] at ht0
  exact sub_eq_zero.mp ht0

-- Step 2.2 symmetric corollary: Additivity on both off-diagonal corners plus the second diagonal.
private lemma map_add_off_off_diag {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    {q : A} (hq : IsStarProjection q) {b₁₂ c₂₁ d₂₂ : A}
    (hb : q * b₁₂ * (1 - q) = b₁₂) (hc : (1 - q) * c₂₁ * q = c₂₁)
    (hd : (1 - q) * d₂₂ * (1 - q) = d₂₂) :
    Φ (b₁₂ + c₂₁ + d₂₂) = Φ b₁₂ + Φ c₂₁ + Φ d₂₂ := by
  have hb' : (1 - (1 - q)) * b₁₂ * (1 - q) = b₁₂ := by rwa [sub_sub_cancel]
  have hc' : (1 - q) * c₂₁ * (1 - (1 - q)) = c₂₁ := by rwa [sub_sub_cancel]
  have h := map_add_diag_off_off hΦ hq.one_sub hd hc' hb'
  rw [show d₂₂ + c₂₁ + b₁₂ = b₁₂ + c₂₁ + d₂₂ by abel] at h
  rw [h]; abel

-- Step 2.3: Additivity across all four Peirce components.
private lemma map_add_peirce₄ {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    {q : A} (hq : IsStarProjection q) {a₁₁ b₁₂ c₂₁ d₂₂ : A}
    (ha : q * a₁₁ * q = a₁₁) (hb : q * b₁₂ * (1 - q) = b₁₂)
    (hc : (1 - q) * c₂₁ * q = c₂₁) (hd : (1 - q) * d₂₂ * (1 - q) = d₂₂) :
    Φ (a₁₁ + b₁₂ + c₂₁ + d₂₂) = Φ a₁₁ + Φ b₁₂ + Φ c₂₁ + Φ d₂₂ := by
  have hcorner : ∀ {r : A} (hr : IsStarProjection r) {x₁₁ x₁₂ x₂₁ x₂₂ : A},
      r * x₁₁ * r = x₁₁ → r * x₁₂ * (1 - r) = x₁₂ →
      (1 - r) * x₂₁ * r = x₂₁ → (1 - r) * x₂₂ * (1 - r) = x₂₂ →
      let u := Φ (x₁₁ + x₁₂ + x₂₁ + x₂₂) - Φ x₁₁ - Φ x₁₂ - Φ x₂₁ - Φ x₂₂
      (1 - r) * u * (1 - r) = 0 ∧ (1 - r) * u * r = 0 ∧ r * u * (1 - r) = 0 := by
    intro r hr x₁₁ x₁₂ x₂₁ x₂₂ hx11 hx12 hx21 hx22 u
    have hx11' : (1 - (1 - r)) * x₁₁ * (1 - (1 - r)) = x₁₁ := by rwa [sub_sub_cancel]
    have hx22_p :
        (1 - r) * (skewLieProd (jordanStarProd 1 (Complex.I • (1 - r))) x₂₂) * (1 - r) =
          skewLieProd (jordanStarProd 1 (Complex.I • (1 - r))) x₂₂ := by
      rw [probe_proj_eq hr.one_sub, peirce_diag_mul_left hr.one_sub hx22,
        peirce_diag_mul_right hr.one_sub hx22, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        mul_add, add_mul, hx22]
    have hu_proj : skewLieProd (jordanStarProd 1 (Complex.I • (1 - r))) u = 0 := by
      apply skewLieProd_sub_eq_zero_of_map_add₄_third hΦ
      rw [skewLieProd_add_right, skewLieProd_add_right, skewLieProd_add_right,
        probe_proj_comp_diag_eq_zero hr.one_sub hx11', zero_add, hΦ.map_zero, zero_add]
      exact map_add_off_off_diag hΦ hr (probe_proj_one_sub_off hr hx12)
        (probe_proj_one_sub_opOff hr hx21) hx22_p
    obtain ⟨h22, h21, h12⟩ := probe_proj_corners_eq_zero hr.one_sub hu_proj
    exact ⟨h22, by simpa only [sub_sub_cancel] using h21,
      by simpa only [sub_sub_cancel] using h12⟩
  set t := Φ (a₁₁ + b₁₂ + c₂₁ + d₂₂) - Φ a₁₁ - Φ b₁₂ - Φ c₂₁ - Φ d₂₂
  obtain ⟨ht22, ht21, ht12⟩ := hcorner hq ha hb hc hd
  have ha' : (1 - (1 - q)) * a₁₁ * (1 - (1 - q)) = a₁₁ := by rwa [sub_sub_cancel]
  have hb' : (1 - (1 - q)) * b₁₂ * (1 - q) = b₁₂ := by rwa [sub_sub_cancel]
  have hc' : (1 - q) * c₂₁ * (1 - (1 - q)) = c₂₁ := by rwa [sub_sub_cancel]
  have ht_alt : Φ (d₂₂ + c₂₁ + b₁₂ + a₁₁) - Φ d₂₂ - Φ c₂₁ - Φ b₁₂ - Φ a₁₁ = t := by
    dsimp only [t]
    rw [show d₂₂ + c₂₁ + b₁₂ + a₁₁ = a₁₁ + b₁₂ + c₂₁ + d₂₂ by abel]; abel
  have ht11' := (hcorner hq.one_sub hd hc' hb' ha').1
  rw [sub_sub_cancel, ht_alt] at ht11'
  have ht0 : t = 0 := eq_zero_of_peirce_eq_zero ht11' ht12 ht21 ht22
  dsimp only [t] at ht0
  rw [sub_sub, sub_sub, sub_sub, ← add_assoc, ← add_assoc] at ht0
  exact sub_eq_zero.mp ht0

-- Step 2.4: Additivity within each off-diagonal Peirce space.
private lemma map_add_off_self {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    {q : A} (hq : IsStarProjection q) {a b : A}
    (ha : q * a * (1 - q) = a) (hb : q * b * (1 - q) = b) :
    Φ (a + b) = Φ a + Φ b := by
  let u : A := (2 : ℂ)⁻¹ • (1 : A)
  have hqb : skewLieProd q b = b := by
    rw [skewLieProd_def, hq.isSelfAdjoint.star_eq, peirce_off_mul_left hq hb,
      peirce_off_mul_self_proj hq hb, sub_zero]
  have ha1q : skewLieProd a (1 - q) = a - star a := by
    rw [skewLieProd_def, peirce_off_mul_right hq ha,
      peirce_pair_mul_left hq.one_sub (peirce_off_star hq ha)]
  have hab : skewLieProd a b = -(b * star a) := by
    rw [skewLieProd_def, ← peirce_off_mul_right hq ha, mul_assoc a (1 - q) b,
      peirce_off_one_sub_mul hq hb, mul_zero, zero_sub]
  have hq1q : skewLieProd q (1 - q) = 0 :=
    skewLieProd_of_isStarProjection_orthogonal hq hq.one_sub hq.mul_one_sub_self
  have hba_diag : q * (-(b * star a)) * q = -(b * star a) := by
    rw [mul_neg, neg_mul, ← mul_assoc q b (star a), peirce_off_mul_left hq hb,
      mul_assoc b (star a) q, peirce_pair_mul_right hq (peirce_off_star hq ha)]
  have hab_off : q * (a + b) * (1 - q) = a + b := by rw [mul_add, add_mul, ha, hb]
  have hnsa_off : (1 - q) * (-star a) * q = -star a := by
    rw [mul_neg, neg_mul, peirce_off_star hq ha]
  have hqa_add : Φ (q + a) = Φ q + Φ a := by
    simpa only [add_zero, hΦ.map_zero] using map_add_diag_off_off hΦ hq
      (by rw [hq.isIdempotentElem, hq.isIdempotentElem]) ha (c₂₁ := 0) (by simp)
  have h1qb_add : Φ ((1 - q) + b) = Φ (1 - q) + Φ b := by
    have h := map_add_off_off_diag hΦ hq hb (c₂₁ := 0) (by simp)
      (by rw [hq.isIdempotentElem.one_sub, hq.isIdempotentElem.one_sub])
    rwa [add_zero, hΦ.map_zero, add_zero, add_comm b (1 - q), add_comm (Φ b) (Φ (1 - q))] at h
  have hasa_add : Φ (a - star a) = Φ a + Φ (-star a) := by
    rw [sub_eq_add_neg]; exact map_add_off_off hΦ hq ha hnsa_off
  have hlhs : Φ (skewLieProd (jordanStarProd u (q + a)) ((1 - q) + b)) =
      Φ (-(b * star a)) + Φ (a + b) + Φ (-star a) := by
    rw [jordanStarProd_inv_two_smul_one_left, skewLieProd_add_left, skewLieProd_add_right,
      skewLieProd_add_right, hq1q, hqb, ha1q, hab,
      show 0 + b + (a - star a + -(b * star a)) = -(b * star a) + (a + b) + (-star a) by abel]
    exact map_add_diag_off_off hΦ hq hba_diag hab_off hnsa_off
  have hrhs : Φ (skewLieProd (jordanStarProd u (q + a)) ((1 - q) + b)) =
      Φ b + (Φ a + Φ (-star a)) + Φ (-(b * star a)) := by
    have hexp : Φ (skewLieProd (jordanStarProd u (q + a)) ((1 - q) + b)) =
        Φ (skewLieProd (jordanStarProd u q) (1 - q)) +
          Φ (skewLieProd (jordanStarProd u q) b) +
          Φ (skewLieProd (jordanStarProd u a) (1 - q)) +
          Φ (skewLieProd (jordanStarProd u a) b) := by
      rw [hΦ.map_triple u (q + a) ((1 - q) + b), hqa_add, h1qb_add, hΦ.map_triple u q (1 - q),
        hΦ.map_triple u q b, hΦ.map_triple u a (1 - q), hΦ.map_triple u a b]
      simp only [jordanStarProd_add_right, skewLieProd_add_left, skewLieProd_add_right]
      abel
    rw [hexp]
    simp only [u, jordanStarProd_inv_two_smul_one_left, hq1q, hqb, ha1q, hab, hΦ.map_zero,
      zero_add, hasa_add]
  have heq := hlhs.symm.trans hrhs
  have hkey : Φ (a + b) - (Φ a + Φ b) =
      (Φ (-(b * star a)) + Φ (a + b) + Φ (-star a)) -
        (Φ b + (Φ a + Φ (-star a)) + Φ (-(b * star a))) := by abel
  rw [heq, sub_self] at hkey
  exact sub_eq_zero.mp hkey

-- Step 2.5: Additivity within each diagonal Peirce space using faithfulness of `1 - q`.
private lemma map_add_diag_self {Φ : A → A} (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    {q : A} (hq : IsStarProjection q)
    (hfaith : ∀ x : A, (∀ c : A, x * c * (1 - q) = 0) → x = 0)
    {a b : A} (ha : q * a * q = a) (hb : q * b * q = b) :
    Φ (a + b) = Φ a + Φ b := by
  set t := Φ (a + b) - Φ a - Φ b
  have ha' : (1 - (1 - q)) * a * (1 - (1 - q)) = a := by rwa [sub_sub_cancel]
  have hb' : (1 - (1 - q)) * b * (1 - (1 - q)) = b := by rwa [sub_sub_cancel]
  have ht_proj : skewLieProd (jordanStarProd 1 (Complex.I • (1 - q))) t = 0 := by
    apply skewLieProd_sub_eq_zero_of_map_add_third hΦ
    rw [skewLieProd_add_right, probe_proj_comp_diag_eq_zero hq.one_sub ha',
      probe_proj_comp_diag_eq_zero hq.one_sub hb', add_zero, hΦ.map_zero, add_zero]
  obtain ⟨ht22, ht21', ht12'⟩ := probe_proj_corners_eq_zero hq.one_sub ht_proj
  have ht_diag : q * t * q = t := by
    have hdec := peirce_decomp q t
    have ht21 : (1 - q) * t * q = 0 := by simpa only [sub_sub_cancel] using ht21'
    have ht12 : q * t * (1 - q) = 0 := by simpa only [sub_sub_cancel] using ht12'
    rw [ht12, ht21, ht22, add_zero, add_zero, add_zero] at hdec
    exact hdec.symm
  have hprod : ∀ {x : A}, q * x * q = x → ∀ c : A,
      skewLieProd (jordanStarProd 1 x) (q * c * (1 - q)) = 2 * (x * c * (1 - q)) := by
    intro x hx c
    have hcs : q * c * (1 - q) * star x = 0 := by
      rw [← peirce_diag_mul_left hq (peirce_diag_star hq hx),
        ← mul_assoc (q * c * (1 - q)) q (star x), mul_one_sub_mul_starProjection hq, zero_mul]
    rw [jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left, skewLieProd_def, hcs,
      sub_zero, ← mul_assoc x (q * c) (1 - q), ← mul_assoc x q c, peirce_diag_mul_right hq hx]
  have h2_off : ∀ {x : A}, q * x * q = x → ∀ c : A,
      q * (2 * (x * c * (1 - q))) * (1 - q) = 2 * (x * c * (1 - q)) := fun {x} hx c ↦ by
    rw [two_mul, mul_add q, add_mul, ← mul_assoc q (x * c) (1 - q), ← mul_assoc q x c,
      peirce_diag_mul_left hq hx, mul_one_sub_mul_one_sub hq, ← two_mul]
  have ht_faith : ∀ c : A, t * c * (1 - q) = 0 := fun c ↦ by
    have ht0 : skewLieProd (jordanStarProd 1 t) (q * c * (1 - q)) = 0 := by
      apply skewLieProd_sub_eq_zero_of_map_add_second hΦ
      rw [jordanStarProd_add_right, skewLieProd_add_left, hprod ha c, hprod hb c]
      exact map_add_off_self hΦ hq (h2_off ha c) (h2_off hb c)
    rw [hprod ht_diag c] at ht0
    exact eq_zero_of_two_mul_eq_zero ht0
  have ht0 : t = 0 := hfaith t ht_faith
  dsimp only [t] at ht0
  rw [sub_sub] at ht0
  exact sub_eq_zero.mp ht0

-- Claim 2: Full additivity of `Φ` on `A`.
private lemma map_add_of_nonlinear {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) {p : A} (hp : IsStarProjection p)
    (hspade : ∀ x : A, (∀ a : A, x * a * p = 0) → x = 0)
    (hclub : ∀ x : A, (∀ a : A, x * a * (1 - p) = 0) → x = 0)
    (x y : A) : Φ (x + y) = Φ x + Φ y := by
  have hdec : ∀ z : A, Φ z = Φ (p * z * p) + Φ (p * z * (1 - p)) +
      Φ ((1 - p) * z * p) + Φ ((1 - p) * z * (1 - p)) := fun z ↦ by
    conv_lhs => rw [peirce_decomp p z]
    exact map_add_peirce₄ hΦ hp (peirce_diag_mk hp z) (peirce_off_mk hp z)
      (peirce_pair_mk hp.one_sub hp z) (peirce_diag_mk hp.one_sub z)
  have hspade' : ∀ z : A, (∀ a : A, z * a * (1 - (1 - p)) = 0) → z = 0 := by
    simpa only [sub_sub_cancel] using hspade
  have hmk21 : ∀ z : A, (1 - p) * ((1 - p) * z * p) * (1 - (1 - p)) = (1 - p) * z * p := fun z ↦ by
    simpa only [sub_sub_cancel] using peirce_off_mk hp.one_sub z
  rw [hdec (x + y), hdec x, hdec y, mul_add p x y, add_mul _ _ p,
    map_add_diag_self hΦ hp hclub (peirce_diag_mk hp x) (peirce_diag_mk hp y),
    add_mul _ _ (1 - p), map_add_off_self hΦ hp (peirce_off_mk hp x) (peirce_off_mk hp y),
    mul_add (1 - p) x y, add_mul _ _ p, map_add_off_self hΦ hp.one_sub (hmk21 x) (hmk21 y),
    add_mul _ _ (1 - p),
    map_add_diag_self hΦ hp.one_sub hspade' (peirce_diag_mk hp.one_sub x)
      (peirce_diag_mk hp.one_sub y)]
  abel

/-! #### Claims 4--6: Projection corners and vanishing of $\Phi(1)$ -/

-- Claim 4: Opposite-diagonal vanishing `q * Φ (1 - q) * q = 0`.
private lemma proj_map_one_sub_proj_eq_zero {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ) {q : A} (hq : IsStarProjection q) :
    q * Φ (1 - q) * q = 0 := by
  have hsa := isSelfAdjoint_map_one hΦ
  have hcomm := commute_map_one hΦ q
  have h1 := hΦ.map_triple 1 (Complex.I • q) (1 - q)
  have hlhs : skewLieProd (jordanStarProd 1 (Complex.I • q)) (1 - q) = 0 := by
    rw [probe_proj_eq hq, hq.mul_one_sub_self, hq.one_sub_mul_self, add_zero, smul_zero]
  have ht1 : skewLieProd (jordanStarProd (Φ 1) (Complex.I • q)) (1 - q) = 0 := by
    have hj : jordanStarProd (Φ 1) q = 2 * (Φ 1 * q) := by
      rw [jordanStarProd_def, hsa.star_eq, ← hcomm, ← two_mul]
    rw [jordanStarProd_smul_right, hj, skewLieProd_I_smul_left, jordanStarProd_two_mul_left,
      jordanStarProd_def, star_mul, hq.isSelfAdjoint.star_eq, hsa.star_eq,
      mul_assoc (Φ 1) q (1 - q), hq.mul_one_sub_self, mul_zero, ← mul_assoc (1 - q) q (Φ 1),
      hq.one_sub_mul_self, zero_mul, add_zero, mul_zero, smul_zero]
  rw [hlhs, hΦ.map_zero, ht1, zero_add] at h1
  have hqq : q * (skewLieProd (jordanStarProd 1 (Φ (Complex.I • q))) (1 - q) +
      skewLieProd (jordanStarProd 1 (Complex.I • q)) (Φ (1 - q))) * q = 0 := by
    rw [← h1, mul_zero, zero_mul]
  have hmid : q * skewLieProd (jordanStarProd 1 (Φ (Complex.I • q))) (1 - q) * q = 0 := by
    set w := Φ (Complex.I • q)
    rw [jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left, skewLieProd_def, two_mul,
      mul_add q, add_mul, mul_sub q (w * (1 - q)) ((1 - q) * star w), sub_mul,
      ← mul_assoc q w (1 - q), mul_one_sub_mul_starProjection hq,
      starProjection_mul_one_sub_mul hq, zero_mul, sub_zero, add_zero]
  have hlast : q * skewLieProd (jordanStarProd 1 (Complex.I • q)) (Φ (1 - q)) * q =
      (4 * Complex.I) • (q * Φ (1 - q) * q) := by
    rw [probe_proj_eq hq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add q, add_mul,
      starProjection_mul_self_mul hq, ← mul_assoc q (Φ (1 - q)) q,
      mul_starProjection_mul_self hq, ← two_smul ℂ, smul_smul]
    congr 1; ring
  rw [mul_add q, add_mul, hmid, zero_add, hlast] at hqq
  exact eq_zero_of_smul_eq_zero_of_ne_zero four_I_ne_zero hqq

-- Claim 5 helper: Equations (2.1) and (2.3) yield `q * star (Φ q) * b = q * Φ q * b`.
private lemma proj_map_proj_star_eq {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    (hadd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) {q : A} (hq : IsStarProjection q)
    {b : A} (hb : q * b * (1 - q) = b) :
    q * star (Φ q) * b = q * Φ q * b := by
  have hsa1 := isSelfAdjoint_map_one hΦ
  have hcomm1 := commute_map_one hΦ
  have hcomp0 : (1 - q) * Φ q * (1 - q) = 0 := by
    simpa only [sub_sub_cancel] using proj_map_one_sub_proj_eq_zero hΦ hq.one_sub
  have hcomp0_star : (1 - q) * star (Φ q) * (1 - q) = 0 := by
    rw [← star_starProjection_mul_starProjection hq.one_sub hq.one_sub, hcomp0, star_zero]
  have corner_add : ∀ u v : A, q * (u + v) * (1 - q) = q * u * (1 - q) + q * v * (1 - q) :=
    fun u v ↦ by rw [mul_add q u v, add_mul]
  have corner_sub : ∀ u v : A, q * (u - v) * (1 - q) = q * u * (1 - q) - q * v * (1 - q) :=
    fun u v ↦ by rw [mul_sub q u v, sub_mul]
  have hqb : q * b = b := peirce_off_mul_left hq hb
  have hb1q : b * (1 - q) = b := peirce_off_mul_right hq hb
  have hbq : b * q = 0 := peirce_off_mul_self_proj hq hb
  have h2qa : skewLieProd (2 * q) b = 2 * b := by
    rw [skewLieProd_two_mul_left, skewLieProd_def, hq.isSelfAdjoint.star_eq, hqb, hbq, sub_zero]
  have hmap2 : Φ (2 * b) = 2 * Φ b := by rw [two_mul, hadd, ← two_mul]
  have hb_kill : ∀ {w : A}, (1 - q) * w * (1 - q) = 0 → b * w * (1 - q) = 0 := fun {w} hw ↦ by
    conv_lhs => rw [← hb1q]
    rw [mul_assoc b (1 - q) w, mul_assoc b ((1 - q) * w) (1 - q), hw, mul_zero]
  have hlast_corner : q * skewLieProd (2 * q) (Φ b) * (1 - q) = 2 * (q * Φ b * (1 - q)) := by
    rw [skewLieProd_two_mul_left, skewLieProd_def, hq.isSelfAdjoint.star_eq, two_mul,
      corner_add, corner_sub, starProjection_mul_self_mul hq, ← mul_assoc q (Φ b) q,
      mul_starProjection_mul_one_sub hq, sub_zero, ← two_mul]
  have h1q_corner : q * skewLieProd (2 * (Φ 1 * q)) b * (1 - q) = Φ 1 * b + Φ 1 * b := by
    have h1b : q * (Φ 1 * b) * (1 - q) = Φ 1 * b := by
      rw [← mul_assoc q (Φ 1) b, ← hcomm1 q, mul_assoc (Φ 1) q b, hqb, mul_assoc (Φ 1) b (1 - q),
        hb1q]
    rw [skewLieProd_two_mul_left, skewLieProd_def, star_mul, hq.isSelfAdjoint.star_eq,
      hsa1.star_eq, ← hcomm1 q, mul_assoc (Φ 1) q b, hqb, ← mul_assoc b (Φ 1) q, ← hcomm1 b,
      mul_assoc (Φ 1) b q, hbq, mul_zero, sub_zero, two_mul, corner_add, h1b]
  -- Equation (2.1): `q * Φ q * b + Φ 1 * b = 0`
  have eq1 : q * Φ q * b + Φ 1 * b = 0 := by
    have ht := hΦ.map_triple 1 q b
    rw [jordanStarProd_one_left_eq_two_mul q, h2qa, hmap2] at ht
    have hc := congr(q * $ht * (1 - q))
    have ht1 : q * skewLieProd (jordanStarProd (Φ 1) q) b * (1 - q) = Φ 1 * b + Φ 1 * b := by
      rw [jordanStarProd_def, hsa1.star_eq, ← hcomm1 q, ← two_mul, h1q_corner]
    have ht2 : q * skewLieProd (jordanStarProd 1 (Φ q)) b * (1 - q) =
        q * Φ q * b + q * Φ q * b := by
      rw [jordanStarProd_one_left_eq_two_mul, skewLieProd_two_mul_left, skewLieProd_def,
        two_mul, corner_add, corner_sub, ← mul_assoc q b (star (Φ q)), hqb, hb_kill hcomp0_star,
        sub_zero, ← mul_assoc q (Φ q) b, mul_assoc (q * Φ q) b (1 - q), hb1q]
    rw [two_mul (Φ b), corner_add, corner_add, corner_add, ht1, ht2, hlast_corner,
      two_mul (q * Φ b * (1 - q))] at hc
    have hkey : 2 * (q * Φ q * b + Φ 1 * b) =
        ((Φ 1 * b + Φ 1 * b) + (q * Φ q * b + q * Φ q * b) +
          (q * Φ b * (1 - q) + q * Φ b * (1 - q))) -
          (q * Φ b * (1 - q) + q * Φ b * (1 - q)) := by rw [two_mul]; abel
    rw [← hc, sub_self] at hkey
    exact eq_zero_of_two_mul_eq_zero hkey
  -- Equation (2.3): `q * Φ q * b + q * star (Φ q) * b + 2 * (Φ 1 * b) = 0`
  have eq3 : q * Φ q * b + q * star (Φ q) * b + (Φ 1 * b + Φ 1 * b) = 0 := by
    have ht := hΦ.map_triple q 1 b
    rw [jordanStarProd_one_right q, hq.isSelfAdjoint.star_eq, ← two_mul q, h2qa, hmap2] at ht
    have hc := congr(q * $ht * (1 - q))
    have ht1 : q * skewLieProd (jordanStarProd (Φ q) 1) b * (1 - q) =
        q * Φ q * b + q * star (Φ q) * b := by
      rw [jordanStarProd_one_right, skewLieProd_def, star_add, star_star, corner_sub,
        mul_add b, corner_add, ← mul_assoc q b (star (Φ q)), hqb, hb_kill hcomp0_star, zero_add,
        ← mul_assoc q b (Φ q), hqb, hb_kill hcomp0, sub_zero, add_mul, corner_add,
        ← mul_assoc q (Φ q) b, mul_assoc (q * Φ q) b (1 - q), hb1q,
        ← mul_assoc q (star (Φ q)) b, mul_assoc (q * star (Φ q)) b (1 - q), hb1q]
    have ht2 : q * skewLieProd (jordanStarProd q (Φ 1)) b * (1 - q) = Φ 1 * b + Φ 1 * b := by
      rw [jordanStarProd_def, hq.isSelfAdjoint.star_eq, ← hcomm1 q, ← two_mul, h1q_corner]
    rw [two_mul (Φ b), corner_add, corner_add, corner_add, ht1, ht2, hlast_corner,
      two_mul (q * Φ b * (1 - q))] at hc
    have hkey : q * Φ q * b + q * star (Φ q) * b + (Φ 1 * b + Φ 1 * b) =
        ((q * Φ q * b + q * star (Φ q) * b) + (Φ 1 * b + Φ 1 * b) +
          (q * Φ b * (1 - q) + q * Φ b * (1 - q))) -
          (q * Φ b * (1 - q) + q * Φ b * (1 - q)) := by abel
    rw [← hc, sub_self] at hkey
    exact hkey
  rw [eq_neg_of_add_eq_zero_right eq1] at eq3
  have hkey : q * star (Φ q) * b - q * Φ q * b =
      q * Φ q * b + q * star (Φ q) * b + (-(q * Φ q * b) + -(q * Φ q * b)) := by abel
  rw [eq3] at hkey
  exact sub_eq_zero.mp hkey

-- Claim 5: Diagonal vanishing `q * Φ q * q = 0` from faithfulness of `1 - q`.
private lemma proj_map_proj_eq_zero {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    (hadd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) {q : A} (hq : IsStarProjection q)
    (hfaith : ∀ x : A, (∀ a : A, x * a * (1 - q) = 0) → x = 0) :
    q * Φ q * q = 0 := by
  have corner_add : ∀ u v : A, q * (u + v) * (1 - q) = q * u * (1 - q) + q * v * (1 - q) :=
    fun u v ↦ by rw [mul_add q u v, add_mul]
  have corner_sub : ∀ u v : A, q * (u - v) * (1 - q) = q * u * (1 - q) - q * v * (1 - q) :=
    fun u v ↦ by rw [mul_sub q u v, sub_mul]
  refine hfaith (q * Φ q * q) fun a ↦ ?_
  set b := q * a * (1 - q)
  have hb : q * b * (1 - q) = b := peirce_off_mk hq a
  have hqb : q * b = b := peirce_off_mul_left hq hb
  have hb1q : b * (1 - q) = b := peirce_off_mul_right hq hb
  have hbq : b * q = 0 := peirce_off_mul_self_proj hq hb
  have h2qa : skewLieProd (2 * q) b = 2 * b := by
    rw [skewLieProd_two_mul_left, skewLieProd_def, hq.isSelfAdjoint.star_eq, hqb, hbq, sub_zero]
  have hlast_corner : q * skewLieProd (2 * q) (Φ b) * (1 - q) = 2 * (q * Φ b * (1 - q)) := by
    rw [skewLieProd_two_mul_left, skewLieProd_def, hq.isSelfAdjoint.star_eq, two_mul,
      corner_add, corner_sub, starProjection_mul_self_mul hq, ← mul_assoc q (Φ b) q,
      mul_starProjection_mul_one_sub hq, sub_zero, ← two_mul]
  -- Equation (2.2): `3 • (q * Φ q * b) + q * star (Φ q) * b = 0`
  have eq2 : (q * Φ q * b + q * Φ q * b + q * Φ q * b) + q * star (Φ q) * b = 0 := by
    have ht := hΦ.map_triple q q b
    rw [jordanStarProd_self_of_isStarProjection hq, h2qa, two_mul b, hadd, ← two_mul (Φ b)] at ht
    have hc := congr(q * $ht * (1 - q))
    have ht1 : q * skewLieProd (jordanStarProd (Φ q) q) b * (1 - q) =
        q * Φ q * b + q * star (Φ q) * b := by
      rw [jordanStarProd_def, skewLieProd_def, star_add, star_mul, star_mul, star_star,
        hq.isSelfAdjoint.star_eq, corner_sub, mul_add b, corner_add, ← mul_assoc b q, hbq,
        zero_mul, mul_zero, zero_mul, zero_add, ← mul_assoc b (Φ q) q,
        ← mul_assoc q (b * Φ q) q, mul_starProjection_mul_one_sub hq, sub_zero, add_mul,
        corner_add, mul_assoc (Φ q) q b, hqb, ← mul_assoc q (Φ q) b,
        mul_assoc (q * Φ q) b (1 - q), hb1q, mul_assoc q (star (Φ q)) b,
        ← mul_assoc q q, hq.isIdempotentElem, ← mul_assoc q (star (Φ q)) b,
        mul_assoc (q * star (Φ q)) b (1 - q), hb1q]
    have ht2 : q * skewLieProd (jordanStarProd q (Φ q)) b * (1 - q) =
        q * Φ q * b + q * Φ q * b := by
      rw [jordanStarProd_def, hq.isSelfAdjoint.star_eq, skewLieProd_def, star_add, star_mul,
        star_mul, hq.isSelfAdjoint.star_eq, corner_sub, mul_add b, corner_add,
        ← mul_assoc b (star (Φ q)) q, ← mul_assoc q (b * star (Φ q)) q,
        mul_starProjection_mul_one_sub hq, zero_add, ← mul_assoc b q, hbq, zero_mul, mul_zero,
        zero_mul, sub_zero, add_mul, corner_add, mul_assoc (Φ q) q b, hqb,
        ← mul_assoc q (q * Φ q) b, starProjection_mul_self_mul hq,
        mul_assoc (q * Φ q) b (1 - q), hb1q, ← mul_assoc q (Φ q) b,
        mul_assoc (q * Φ q) b (1 - q), hb1q]
    rw [two_mul (Φ b), corner_add, corner_add, corner_add, ht1, ht2, hlast_corner,
      two_mul (q * Φ b * (1 - q))] at hc
    have hkey : (q * Φ q * b + q * Φ q * b + q * Φ q * b) + q * star (Φ q) * b =
        ((q * Φ q * b + q * star (Φ q) * b) + (q * Φ q * b + q * Φ q * b) +
          (q * Φ b * (1 - q) + q * Φ b * (1 - q))) -
          (q * Φ b * (1 - q) + q * Φ b * (1 - q)) := by abel
    rw [← hc, sub_self] at hkey
    exact hkey
  rw [proj_map_proj_star_eq hΦ hadd hq hb] at eq2
  have h4 : 2 * (2 * (q * Φ q * b)) = 0 := by
    have hkey : 2 * (2 * (q * Φ q * b)) =
        (q * Φ q * b + q * Φ q * b + q * Φ q * b) + q * Φ q * b := by
      rw [two_mul, two_mul]; abel
    rwa [eq2] at hkey
  have hxb : q * Φ q * b = 0 := eq_zero_of_two_mul_eq_zero (eq_zero_of_two_mul_eq_zero h4)
  simpa only [b, mul_assoc] using hxb

-- Claim 6: `Φ 1 = 0`.
private lemma map_one_eq_zero {Φ : A → A}
    (hΦ : IsNonlinearMixedJordanTripleStarDerivation Φ)
    (hadd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) {p : A} (hp : IsStarProjection p)
    (hspade : ∀ x : A, (∀ a : A, x * a * p = 0) → x = 0)
    (hclub : ∀ x : A, (∀ a : A, x * a * (1 - p) = 0) → x = 0) :
    Φ 1 = 0 := by
  have hcomm := commute_map_one hΦ p
  have hspade' : ∀ x : A, (∀ a : A, x * a * (1 - (1 - p)) = 0) → x = 0 := by
    simpa only [sub_sub_cancel] using hspade
  have hp1p : Φ 1 = Φ p + Φ (1 - p) := by rw [← hadd, add_sub_cancel]
  have h11 : p * Φ 1 * p = 0 := by
    rw [hp1p, mul_add, add_mul, proj_map_proj_eq_zero hΦ hadd hp hclub,
      proj_map_one_sub_proj_eq_zero hΦ hp, add_zero]
  have h22 : (1 - p) * Φ 1 * (1 - p) = 0 := by
    have h212 : (1 - p) * Φ p * (1 - p) = 0 := by
      simpa only [sub_sub_cancel] using proj_map_one_sub_proj_eq_zero hΦ hp.one_sub
    rw [hp1p, mul_add, add_mul, h212, proj_map_proj_eq_zero hΦ hadd hp.one_sub hspade', add_zero]
  have h12 : p * Φ 1 * (1 - p) = 0 := by rw [← hcomm, mul_assoc, hp.mul_one_sub_self, mul_zero]
  have h21 : (1 - p) * Φ 1 * p = 0 := by
    rw [← commute_map_one hΦ (1 - p), mul_assoc, hp.one_sub_mul_self, mul_zero]
  exact eq_zero_of_peirce_eq_zero h11 h12 h21 h22

end ComplexStarAlgebraHelpers

/-! ### Main theorem and prime $*$-algebra corollary -/

section MainResults

/-- Let $A$ be a unital complex $*$-algebra containing a $*$-projection $p$ such that
$(\forall a \in A,\; x a p = 0) \implies x = 0$ and
$(\forall a \in A,\; x a (1 - p) = 0) \implies x = 0$. Then a map $\Phi : A \to A$ is a nonlinear
mixed Jordan triple $*$-derivation if and only if $\Phi$ is an additive $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_isAdditiveStarDerivation
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {p : A} (hp : IsStarProjection p)
    (hspade : ∀ x : A, (∀ a : A, x * a * p = 0) → x = 0)
    (hclub : ∀ x : A, (∀ a : A, x * a * (1 - p) = 0) → x = 0)
    (Φ : A → A) :
    IsNonlinearMixedJordanTripleStarDerivation Φ ↔ IsAdditiveStarDerivation Φ := by
  refine ⟨fun hΦ ↦ ?_, IsAdditiveStarDerivation.isNonlinearMixedJordanTripleStarDerivation⟩
  have hadd : ∀ a b : A, Φ (a + b) = Φ a + Φ b := map_add_of_nonlinear hΦ hp hspade hclub
  have h1 : Φ 1 = 0 := map_one_eq_zero hΦ hadd hp hspade hclub
  have hskew : ∀ a b : A, Φ (skewLieProd a b) = skewLieProd (Φ a) b + skewLieProd a (Φ b) :=
    map_skewLieProd_of_map_one_eq_zero hΦ hadd h1
  have hstar : ∀ a : A, Φ (star a) = star (Φ a) := map_star_of_map_skewLieProd hadd h1 hskew
  -- Claim 9: Inner-derivation gauge normalization `φ a = Φ a - (a * t - t * a)`.
  let t : A := p * Φ p * (1 - p) - (1 - p) * Φ p * p
  have ht_skew : t + star t = 0 := by
    have hstar_p : star (Φ p) = Φ p := by rw [← hstar p, hp.isSelfAdjoint.star_eq]
    dsimp only [t]
    rw [star_sub, star_starProjection_mul_starProjection hp hp.one_sub,
      star_starProjection_mul_starProjection hp.one_sub hp, hstar_p]
    abel
  let δ : A → A := fun a ↦ a * t - t * a
  have hδ : IsAdditiveStarDerivation δ := innerDerivation_isAdditiveStarDerivation t ht_skew
  let φ : A → A := fun a ↦ Φ a - δ a
  have hφ_add : ∀ a b : A, φ (a + b) = φ a + φ b := fun a b ↦ by
    have hδ_add : δ (a + b) = δ a + δ b := hδ.map_add a b
    dsimp only [φ]; rw [hadd, hδ_add]; abel
  have hφ0 : φ 0 = 0 := by
    have hδ0 : δ 0 = 0 := hδ.map_zero
    dsimp only [φ]; rw [hΦ.map_zero, hδ0, sub_zero]
  have hφ_skew : ∀ a b : A, φ (skewLieProd a b) = skewLieProd (φ a) b + skewLieProd a (φ b) :=
    fun a b ↦ by
      have hδ_skew := hδ.map_skewLieProd a b
      dsimp only [φ, δ] at hδ_skew ⊢
      rw [hskew, hδ_skew]; simp only [skewLieProd_sub_left, skewLieProd_sub_right]; abel
  have hφp : φ p = 0 := by
    have hpt : p * t = p * Φ p * (1 - p) := by
      dsimp only [t]
      rw [mul_sub p, ← mul_assoc p (p * Φ p) (1 - p), starProjection_mul_self_mul hp,
        ← mul_assoc p ((1 - p) * Φ p) p, starProjection_mul_one_sub_mul hp, zero_mul, sub_zero]
    have htp : t * p = -((1 - p) * Φ p * p) := by
      dsimp only [t]
      rw [sub_mul, mul_one_sub_mul_starProjection hp, mul_starProjection_mul_self hp, zero_sub]
    have hp_dec := peirce_decomp p (Φ p)
    have hp22 : (1 - p) * Φ p * (1 - p) = 0 := by
      simpa only [sub_sub_cancel] using proj_map_one_sub_proj_eq_zero hΦ hp.one_sub
    rw [proj_map_proj_eq_zero hΦ hadd hp hclub, hp22, zero_add, add_zero] at hp_dec
    dsimp only [φ, δ]
    rw [hpt, htp, sub_neg_eq_add, ← hp_dec, sub_self]
  have hφ1p : φ (1 - p) = 0 := by
    have hφ1 : φ 1 = 0 := by
      have hδ1 : δ 1 = 0 := hδ.map_one
      dsimp only [φ]; rw [h1, hδ1, sub_zero]
    have hsum : φ p + φ (1 - p) = 0 := by rw [← hφ_add, add_sub_cancel, hφ1]
    rwa [hφp, zero_add] at hsum
  -- Claims 10--12: Peirce invariance and Leibniz rule for `φ`, then transfer back to `Φ`.
  have hoff_p : ∀ {z : A}, p * z * (1 - p) = z → p * φ z * (1 - p) = φ z :=
    fun hz ↦ gauge_peirce_off hφ_skew hp hφp hz
  have hopOff_p : ∀ {z : A}, (1 - p) * z * p = z → (1 - p) * φ z * p = φ z := by
    intro z hz
    have hz' : (1 - p) * z * (1 - (1 - p)) = z := by rwa [sub_sub_cancel]
    simpa only [sub_sub_cancel] using gauge_peirce_off hφ_skew hp.one_sub hφ1p hz'
  have hdiag_p : ∀ {z : A}, p * z * p = z → p * φ z * p = φ z :=
    fun hz ↦ gauge_peirce_diag hφ0 hφ_skew hp hφ1p hoff_p hspade hz
  have hcompDiag_p : ∀ {z : A}, (1 - p) * z * (1 - p) = z → (1 - p) * φ z * (1 - p) = φ z := by
    intro z hz
    have hφ11p : φ (1 - (1 - p)) = 0 := by rwa [sub_sub_cancel]
    have hoff_1p : ∀ {w : A}, (1 - p) * w * (1 - (1 - p)) = w →
        (1 - p) * φ w * (1 - (1 - p)) = φ w := fun hw ↦ by
      rw [sub_sub_cancel] at hw ⊢; exact hopOff_p hw
    exact gauge_peirce_diag hφ0 hφ_skew hp.one_sub hφ11p hoff_1p hclub hz
  have hφ_deriv : IsAdditiveDerivation φ :=
    gauge_isAdditiveDerivation hφ_add hφ_skew hp hdiag_p hoff_p hopOff_p hcompDiag_p hspade hclub
  have hΦ_deriv : IsAdditiveDerivation Φ := by
    have hsum := hφ_deriv.add hδ.isAdditiveDerivation
    rwa [show (fun a ↦ φ a + δ a) = Φ by ext a; exact sub_add_cancel (Φ a) (δ a)] at hsum
  exact ⟨hΦ_deriv, hstar⟩

/-- A nontrivial unital ring $A$ satisfying
$(\forall r \in A,\; a r b = 0) \implies a = 0 \vee b = 0$ for all $a, b \in A$ is a prime ring
(`IsPrimeRing A`). -/
theorem isPrimeRing_of_forall_mul_mul_eq_zero {A : Type*} [Ring A] [Nontrivial A]
    (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0) :
    IsPrimeRing A :=
  isPrimeRing_iff_forall_mul_mul_eq_zero.mpr ⟨‹Nontrivial A›, hprime⟩

/-- Let $A$ be a prime unital complex $*$-algebra containing a nontrivial $*$-projection $p$
($p \neq 0$ and $p \neq 1$). Then a map $\Phi : A \to A$ is a nonlinear mixed Jordan triple
$*$-derivation if and only if $\Phi$ is an additive $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [IsPrimeRing A]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (Φ : A → A) :
    IsNonlinearMixedJordanTripleStarDerivation Φ ↔ IsAdditiveStarDerivation Φ := by
  have hprime := (isPrimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp ‹IsPrimeRing A›
  have hspade : ∀ x : A, (∀ a : A, x * a * p = 0) → x = 0 := fun x hx ↦
    (hprime.2 x p hx).resolve_right hp0
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hclub : ∀ x : A, (∀ a : A, x * a * (1 - p) = 0) → x = 0 := fun x hx ↦
    (hprime.2 x (1 - p) hx).resolve_right h1p
  exact isNonlinearMixedJordanTripleStarDerivation_iff_isAdditiveStarDerivation hp hspade hclub Φ

/-- The $2 \times 2$ complex matrix algebra $M_2(\mathbb{C})$ is a prime ring. -/
theorem isPrimeRing_matrix_fin_two_complex : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [matrix_isPrimeRing_iff]
  refine isPrimeRing_of_forall_mul_mul_eq_zero fun a b hab ↦ ?_
  have h1 := hab 1
  rw [mul_one] at h1
  exact mul_eq_zero.mp h1

/-- Concrete instantiation on $M_2(\mathbb{C})$: every nonlinear mixed Jordan triple
$*$-derivation on $M_2(\mathbb{C})$ is an additive $*$-derivation, and conversely. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_matrix_fin_two_complex
    (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsNonlinearMixedJordanTripleStarDerivation Φ ↔ IsAdditiveStarDerivation Φ := by
  let _ := isPrimeRing_matrix_fin_two_complex
  exact isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing
    isStarProjection_diagonal_one_zero diagonal_one_zero_ne_zero diagonal_one_zero_ne_one Φ

end MainResults

end StarAlgebra
